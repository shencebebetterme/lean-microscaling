"""Exercise the file CLI, exact binding and actual positive and negative proofs."""
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from ggml import oracle, pulse

ROOT = Path(__file__).resolve().parents[1]
CLI = [sys.executable, ROOT / "scripts/ggml_trace.py"]
CPU = ROOT / "examples/ggml-cpu.json"
FMA = ROOT / "examples/ggml-fma.json"
BAD = ROOT / "examples/ggml-bad-prefix.json"


def call(*args, status=0, diagnostic=None):
    result = subprocess.run([*CLI, *args], capture_output=True)
    if result.returncode != status or (diagnostic and diagnostic not in result.stderr):
        raise AssertionError((args, result.returncode, result.stderr[:1024], result.stdout[:512]))
    return result.stdout


def prove(trace, proof, status):
    expected = json.loads(call(trace, status=status))
    source = call("--emit-lean", trace)
    proof.write_bytes(source)
    verified = json.loads(call("--verify", proof, trace, status=status))
    assert verified == dict(expected, verified=True)
    assert b"decide +kernel" in source
    assert (b"capture.FirstIssue" if status else b"capture.Verified") in source
    if expected.get("final_matches"):
        assert b"theorem counterexample" in source
    return source


def capture(ps, policy="split"):
    words, report = oracle(ps, policy)
    words += ["ffffffff"] * (len(ps) - len(words))
    blocks = [dict(mx=x.hex(), q8=y.hex(), word=w) for (x, y), w in zip(ps, words)]
    return dict(version=1, lanes=32*len(ps), policy=policy, blocks=blocks), report


def malformed(write, original):
    def reject(data):
        path = write(data)
        assert not call(path, status=2)
        assert not call("--emit-lean", path, status=2)

    for key in original:
        trace = deepcopy(original)
        del trace[key]
        reject(trace)
    for i, block in enumerate(original["blocks"]):
        for key in block:
            trace = deepcopy(original)
            del trace["blocks"][i][key]
            reject(trace)
    reject(dict(original, unknown=True))
    reject(dict(original, version=True))
    reject(dict(original, policy="automatic"))
    reject(dict(original, lanes=192.0))
    reject(dict(original, blocks=[], lanes=0))
    reject(dict(original, blocks=original["blocks"][:-1]))
    for key, value in (("mx", "ff" + "00" * 16), ("mx", "00" * 16),
                       ("q8", "007c" + "00" * 32), ("q8", "00" * 35),
                       ("word", "0123456g"), ("word", "0x00000000"),
                       ("word", 0), ("extra", 0)):
        trace = deepcopy(original)
        trace["blocks"][-1][key] = value
        reject(trace)
    reject(b'{"lanes":192,' + CPU.read_bytes()[1:])
    reject(CPU.read_bytes().replace(b'"mx":', b'"mx":"", "mx":', 1))
    reject(b"\xff")
    reject(b"[" * 5000)
    reject(CPU.read_bytes().ljust(256 * 1024 + 1))
    reject(dict(original, lanes=32*257, blocks=original["blocks"][:1]*257))


def main(folder):
    trace = folder / "trace.json"
    proof = folder / "Proof.lean"

    def write(data):
        trace.write_bytes(data if isinstance(data, bytes) else json.dumps(data).encode())
        return trace

    cpu = json.loads(CPU.read_bytes())
    fma = json.loads(FMA.read_bytes())
    bad = json.loads(BAD.read_bytes())
    assert cpu["blocks"][1]["word"] == "4684fb36"
    assert fma["blocks"][1]["word"] == "4684fb37"
    assert fma["blocks"][2:] == cpu["blocks"][2:]
    assert bad == dict(fma, policy="split")
    assert json.loads(call(BAD, status=1)) == dict(valid=False, reason="mismatch", index=1,
                                                  expected="4684fb36", observed="4684fb37",
                                                  final_matches=True)
    for path, status in ((FMA, 0), (BAD, 1), (CPU, 0)):
        source = prove(path, proof, status)

    def mismatch(file):
        assert not call("--verify", proof, file, status=2, diagnostic=b"certificate mismatch")

    mismatch(FMA)
    mismatch(BAD)
    mismatch(write(CPU.read_bytes() + b"\n"))
    # Changing an idle lane leaves every sum unchanged. It still changes the
    # capture, so the original proof cannot authorize this alternate trace.
    harmless = deepcopy(cpu)
    harmless["blocks"][0]["mx"] = harmless["blocks"][0]["mx"][:-2] + "01"
    assert call(write(harmless)) == call(CPU)
    mismatch(trace)
    proof.write_bytes(source[:-1])
    mismatch(CPU)
    marker = folder / "unexpected"
    proof.write_bytes(source + f'#eval IO.FS.writeFile "{marker}" "ran"\n'.encode())
    mismatch(CPU)
    assert not marker.exists()

    # Only execute a numeric mutation of our own proof to confirm kernel rejection.
    generated = folder / "LocalEdit.lean"
    word = str(int(cpu["blocks"][1]["word"], 16)).encode()
    assert word in source
    generated.write_bytes(source.replace(word, str(int(word)+1).encode(), 1))
    result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", generated],
                            cwd=ROOT, capture_output=True)
    assert result.returncode == 1 and b"error" in result.stdout

    for data in (cpu, fma):
        for i in range(len(data["blocks"])):
            changed = deepcopy(data)
            row = changed["blocks"][i]
            row["word"] = f'{int(row["word"], 16) ^ 1:08x}'
            failure = json.loads(call(write(changed), status=1))
            assert failure["index"] == i and failure["reason"] == "mismatch"
            assert failure["final_matches"] == (i + 1 != len(data["blocks"]))

    malformed(write, cpu)
    for ps in ([pulse(254, delta=0x4400)], [pulse(254, 4)], [pulse(254, 2)] * 2):
        data, expected = capture(ps)
        assert json.loads(call(write(data), status=1)) == expected
        prove(trace, proof, 1)

    data, expected = capture([pulse()] * 16)
    assert json.loads(call(write(data))) == expected
    prove(trace, proof, 0)
    data, expected = capture([pulse()] * 256)
    assert json.loads(call(write(data))) == expected
    call("--emit-lean", trace, status=2, diagnostic=b"at most 16 blocks")
    print("GGML capture checks passed for both policies, 12 corruptions, all overflow stages,"
          " malformed records and certificate substitutions.")


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        main(Path(tmp))
