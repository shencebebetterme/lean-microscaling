"""Opt-in replay of the pinned llama.cpp CPU kernel and an explicit FMA variant."""
import argparse
import ctypes
import hashlib
import json
import os
import struct
from pathlib import Path
import subprocess
import sys
import tempfile
import urllib.request

from floating import batch
from ggml import CONTRACTION, POLICIES, TINY, cases, oracle, pulse, trace_args

REV = "4ce0974e706b419540b3b3e94d08210963761654"
FILES = {
    "ggml/src/ggml-cpu/quants.c": "81089f7cb6d4dc0ef84f65e590da0065074a69545a4c3f0bcc9c52fb9a85c8ef",
    "ggml/src/ggml-impl.h": "61cbc03968188c6e04ea15d1630710597b6a633455a3487919496a7c7655c126",
    "ggml/src/ggml-common.h": "3b434c853ae2eebaa437f0ca094fc78f863060b51b9684b41259579b90318674",
}
KERNEL = "ggml_vec_dot_mxfp4_q8_0_generic"

PREAMBLE = r"""
#include <assert.h>
#include <float.h>
#include <math.h>
#include <stdint.h>
#include <string.h>
#define GGML_COMMON_DECL_C
#define GGML_COMMON_IMPL_C
#include "ggml-common.h"
typedef uint16_t ggml_fp16_t;
#define UNUSED(x) (void)(x)
#define GGML_RESTRICT restrict
#define GGML_CPU_FP16_TO_FP32 ggml_compute_fp16_to_fp32
#define GGML_E8M0_TO_FP32_HALF ggml_e8m0_to_fp32_half
static_assert(sizeof(float) == 4 && FLT_RADIX == 2 && FLT_MANT_DIG == 24 &&
              FLT_MAX_EXP == 128 && FLT_EVAL_METHOD == 0, "need strict binary32");
"""

WRAPPER = r"""
// Replay each prefix so the oracle requires no instrumentation of the generic loop.
uint32_t replay(int fused, int n, const uint8_t *xs, const uint8_t *ys) {
    assert(n > 0 && n <= 256);
    block_mxfp4 x[256];
    block_q8_0 y[256];
    memcpy(x, xs, n * sizeof(*x));
    memcpy(y, ys, n * sizeof(*y));
    float out;
    if (fused)
        dot_fma(32*n, &out, 0, x, 0, y, 0, 1);
    else
        ggml_vec_dot_mxfp4_q8_0_generic(32*n, &out, 0, x, 0, y, 0, 1);
    return fp32_to_bits(out);
}

// Instrumented copies expose every observation in a single call.
uint32_t record(int fused, int n, const uint8_t *xs, const uint8_t *ys, uint32_t *words) {
    assert(n > 0 && n <= 256);
    block_mxfp4 x[256];
    block_q8_0 y[256];
    memcpy(x, xs, n * sizeof(*x));
    memcpy(y, ys, n * sizeof(*y));
    float out;
    if (fused)
        record_fma(32*n, &out, 0, x, 0, y, 0, 1, words);
    else
        record_split(32*n, &out, 0, x, 0, y, 0, 1, words);
    return fp32_to_bits(out);
}
"""


def sources(checkout):
    result = {}
    for name, expected in FILES.items():
        if checkout is None:
            url = f"https://raw.githubusercontent.com/ggml-org/llama.cpp/{REV}/{name}"
            with urllib.request.urlopen(url, timeout=60) as response:
                data = response.read()
        else:
            data = (checkout / name).read_bytes()
        if hashlib.sha256(data).hexdigest() != expected:
            raise ValueError(f"{name} differs from llama.cpp {REV}")
        result[Path(name).name] = data.decode("utf8")
    return result


def extract(source, signature):
    if source.count(signature) != 1:
        raise ValueError(f"unexpected signature count for {signature}")
    start = source.index(signature)
    return source[start:source.index("\n}", start)+2] + "\n"


def compile_kernel(files, directory):
    impl = files["ggml-impl.h"]
    helpers = "".join(extract(impl, sig) for sig in (
        "static inline float fp32_from_bits(",
        "static inline uint32_t fp32_to_bits(",
        "static inline float ggml_compute_fp16_to_fp32(",
        "static inline float ggml_e8m0_to_fp32_half(",
    ))
    original = extract(files["quants.c"], f"void {KERNEL}(")
    stmt = "sumf += d * (sumi1 + sumi2);"
    if original.count(stmt) != 1:
        raise ValueError("unexpected accumulation expression")
    fused_stmt = "sumf = fmaf(d, (float)(sumi1 + sumi2), sumf);"
    fused = original.replace(KERNEL, "dot_fma").replace(stmt, fused_stmt)

    def instrument(function, name, target, statement):
        signature = "int nrc) {"
        if function.count(signature) != 1 or function.count(statement) != 1:
            raise ValueError("unexpected generic loop")
        return (function.replace(name, target)
                .replace(signature, "int nrc, uint32_t *words) {")
                .replace(statement, statement + "\n        words[ib] = fp32_to_bits(sumf);"))

    logged = instrument(original, KERNEL, "record_split", stmt) + instrument(
        fused, "dot_fma", "record_fma", fused_stmt)
    (directory / "ggml-common.h").write_text(files["ggml-common.h"], encoding="utf8")
    source = directory / "replay.c"
    source.write_text(PREAMBLE + helpers + original + fused + logged + WRAPPER, encoding="utf8")
    library = directory / "replay.so"
    subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-O2", "-fno-fast-math",
                    "-ffp-contract=off", "-fPIC", "-shared", source, "-o", library, "-lm"],
                   check=True)
    lib = ctypes.CDLL(str(library))
    replay = lib.replay
    replay.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.c_char_p, ctypes.c_char_p]
    replay.restype = ctypes.c_uint32
    record = lib.record
    record.argtypes = [*replay.argtypes, ctypes.POINTER(ctypes.c_uint32)]
    record.restype = ctypes.c_uint32
    return replay, record


def captured_words(replay, record, mode, ps):
    """Compare single-pass logging with independent calls on all prefixes."""
    assert 0 < len(ps) <= 256 and all(len(x) == 17 and len(y) == 34 for x, y in ps)
    xs = b"".join(x for x, _ in ps)
    ys = b"".join(y for _, y in ps)
    words = (ctypes.c_uint32 * len(ps))()
    final = record(mode, len(ps), xs, ys, words)
    assert words[-1] == final
    assert list(words) == [replay(mode, i+1, xs, ys) for i in range(len(ps))]
    return [f"{w:08x}" for w in words]


def fixtures(replay, record, export, work):
    # The first two blocks reveal contraction. Adding and subtracting 2**24
    # hides the one-bit difference. Include both nibble halves and underflow.
    dense = (bytes([122] + [(37*i + 11) & 255 for i in range(16)]),
             bytes([1, 188] + [(53*i + 9) & 255 for i in range(32)]))
    ps = CONTRACTION + [pulse(152), pulse(152, -1), dense, TINY]
    split, fused = [captured_words(replay, record, mode, ps) for mode in (0, 1)]
    assert split[1] == "4684fb36" and fused[1] == "4684fb37"
    assert split[:1] == fused[:1] and split[2:] == fused[2:]
    for name, policy, words in [("ggml-cpu", "split", split), ("ggml-fma", "fused", fused),
                                ("ggml-bad-prefix", "split", fused)]:
        blocks = [dict(mx=x.hex(), q8=y.hex(), word=w) for (x, y), w in zip(ps, words)]
        data = dict(version=1, policy=policy, lanes=32*len(ps), blocks=blocks)
        raw = (json.dumps(data, indent=2) + "\n").encode()
        path = (export or Path(__file__).resolve().parents[1] / "examples") / (name + ".json")
        if export:
            path.write_bytes(raw)
        else:
            assert path.read_bytes() == raw, path
        snapshot = work / path.name
        snapshot.write_bytes(raw)
        cli = [sys.executable, str(Path(__file__).resolve().parents[1] / "scripts/ggml_trace.py")]
        certificate = work / "GGMLReplay.lean"
        certificate.write_bytes(subprocess.check_output([*cli, "--emit-lean", snapshot]))
        result = subprocess.run([*cli, "--verify", certificate, snapshot], stdout=subprocess.PIPE)
        assert result.returncode == int(name == "ggml-bad-prefix")
        assert json.loads(result.stdout)["verified"]
    print("Verified single-pass CPU capture, explicit fmaf and a final-word-preserving mismatch.")


def compare(replay, record, send):
    count = dict.fromkeys(POLICIES, 0)
    overflow = 0
    for ps in cases():
        for mode, policy in enumerate(POLICIES):
            words, report = oracle(ps, policy)
            observed = captured_words(replay, record, mode, ps)
            assert observed[:len(words)] == words, (policy, ps, observed, words)
            count[policy] += len(words)
            if not report["valid"]:
                # From the first overflow onwards the formal profile stops.
                assert int(observed[len(words)], 16) & 0x7f800000 == 0x7f800000
                overflow += 1
            result = send(*trace_args(ps, policy, observed))
            assert result == report, (policy, ps, result, report)
    print(f"llama.cpp {REV} matched {count['split']:,} generic CPU prefixes and "
          f"{count['fused']:,} explicit fmaf variant prefixes, plus {overflow} overflow stops.")


def all_halves(replay, record, send):
    """Run each binary16 magnitude followed by its negation, returning the sum to zero."""
    for start in range(0, 31744, 128):
        ps = [pulse(delta=m | sign) for m in range(start, start+128) for sign in (0, 32768)]
        words = captured_words(replay, record, 0, ps)
        expected = [struct.pack(">f", struct.unpack("<e", y[:2])[0]).hex()
                    if i % 2 == 0 else "00000000" for i, (_, y) in enumerate(ps)]
        assert words == expected, start
        report = send(*trace_args(ps, "split", words))
        assert report["valid"] and report["word"] == "00000000" and report["bound"] == "0", report
    print("Checked all 63,488 finite binary16 delta words through paired CPU traces.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--download", action="store_true", help="download three pinned files")
    group.add_argument("--checkout", type=Path, help="read files from a local llama.cpp tree")
    parser.add_argument("--export", type=Path,
                        help="write three fixture files here instead of comparing checked-in bytes")
    args = parser.parse_args()
    if sys.byteorder != "little":
        parser.error("requires a little-endian host")
    with tempfile.TemporaryDirectory() as work:
        replay, record = compile_kernel(sources(args.checkout), Path(work))
        fixtures(replay, record, args.export, Path(work))
        with batch() as send:
            compare(replay, record, send)
            all_halves(replay, record, send)


if __name__ == "__main__":
    main()
