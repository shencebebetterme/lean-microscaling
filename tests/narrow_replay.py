"""Offline replay, exact binding, malformed cases and a standard-library rounding oracle."""
from copy import deepcopy
import hashlib
import json
from pathlib import Path
from random import Random
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
CLI = [sys.executable, "-S", ROOT / "scripts/narrow.py"]
sys.path.insert(0, str(ROOT / "scripts"))
from narrow import HALF, SINGLE, MAX_BYTES, MAX_BLOCKS, rne, term, ticks  # noqa: E402


def call(*args, status, reason=b""):
    reply = subprocess.run([*CLI, *args], capture_output=True)
    if reply.returncode != status or reason not in reply.stderr:
        raise AssertionError((args, reply.returncode, reply.stderr[:2000], reply.stdout[:500]))
    if status == 2:
        assert not reply.stdout and b"Traceback" not in reply.stderr
        return None
    assert not reply.stderr
    return json.loads(reply.stdout)


def adjacent():
    """Python's binary64 input is exact for every centre and perturbation here."""
    errors = 0
    for i in range(0x7BFF):
        a = struct.unpack(">e", i.to_bytes(2, "big"))[0]
        b = struct.unpack(">e", (i+1).to_bytes(2, "big"))[0]
        midpoint, epsilon = (a+b)/2, (b-a)*2.0**-27
        for sign in (-1, 1):
            for side in (-1, 0, 1):
                x = sign * (midpoint+side*epsilon)
                exact = int(x*2**298)
                acc = int.from_bytes(struct.pack(">f", x), "big")
                direct = int.from_bytes(struct.pack(">e", x), "big")
                staged = int.from_bytes(struct.pack(">e", sign*midpoint), "big")
                assert rne(exact, SINGLE) == acc
                assert ticks(acc, SINGLE) == int(sign*midpoint*2**298)
                assert rne(exact, HALF) == direct
                assert rne(ticks(acc, SINGLE), HALF) == staged
                errors += staged != direct
    assert errors == 63486
    assert rne(65520*2**298, HALF) is None
    assert rne(65520*2**298-1, HALF) == 0x7BFF
    assert rne(0, HALF, negative_zero=True) == 0x8000
    assert rne(-(2**148), SINGLE) == 0x80000000
    assert rne(-(2**148+1), SINGLE) == 0x80000001
    assert rne(2**426, SINGLE) is None
    print("Narrowing oracle passed 190,458 signed boundary probes, including 63,486 double roundings.")


def randomized(folder):
    """Vary both scales and every nibble. Flip a low bit at each observed stage."""
    subprocess.run(["lake", "--wfail", "build", "narrow-test"], cwd=ROOT, check=True)
    rng = Random(0x4E4152524F57)

    def block():
        # The product scale 2^e keeps the block dot exactly representable in
        # binary32. The two independent exponents can be very different.
        shift = 254 + rng.randint(-140, 4)
        sx = rng.randint(max(0, shift-254), min(254, shift))
        sy = shift-sx
        a, b = (bytes(rng.randrange(16) for _ in range(32)) for _ in range(2))
        x = term(dict(left=dict(scale=sx, codes=a), right=dict(scale=sy, codes=b)))
        w = rne(x, SINGLE)
        assert ticks(w, SINGLE) == x
        return x, struct.pack("<B32sB32sI", sx, a, sy, b, w)

    path = folder / "random.bin"
    mismatches = 0
    with path.open("wb") as f:
        for _ in range(2048):
            x, a = block()
            y, b = block()
            acc = rne(x+y, SINGLE)
            output = rne(ticks(acc, SINGLE), HALF)
            comparison = rne(x+y, HALF)
            expected = int(output != comparison)
            mismatches += expected
            row = a + b + struct.pack("<IHHB", acc, output, comparison, expected)
            f.write(row)
            for index, code in ((66, 2), (136, 2), (140, 3), (144, 4), (146, 5)):
                edit = bytearray(row)
                edit[index] ^= 1
                edit[-1] = code
                f.write(edit)
    answer = subprocess.check_output([ROOT / ".lake/build/bin/narrow-test", path], text=True)
    assert answer.strip() == f"12288 rows, {mismatches} double roundings"
    print("Lean agreed on 2,048 seeded dots and 10,240 single-bit edits across five observations.")


def malformed(folder, original):
    count = 0
    path = folder / "malformed.json"
    proof = folder / "invalid.lean"

    def reject(obj):
        nonlocal count
        path.write_bytes(obj if isinstance(obj, bytes) else json.dumps(obj).encode())
        call(path, "--write", proof, status=2)
        assert not proof.exists()
        count += 1

    for key in original:
        reject({k: v for k, v in original.items() if k != key})
    for key, value in [("version", True), ("version", 1.0), ("version", 2), ("extra", 1),
                       ("blocks", []), ("blocks", original["blocks"][:1]*(MAX_BLOCKS+1)),
                       ("blocks", [None]), ("accumulator", 0), ("accumulator", "ffff0000"),
                       ("output", "7c00"), ("comparison", "fc01"), ("output", "000"),
                       ("output", "00\n0"), ("comparison", "0x00")]:
        reject(dict(original, **{key: value}))
    for name, value in [("scale", True), ("scale", -1), ("scale", 255), ("scale", 1.0),
                        ("codes", "0"*31), ("codes", "0"*33), ("codes", [0]*32),
                        ("codes", "0"*31+"g"), ("codes", "0"*31+"\n"), ("extra", None)]:
        data = deepcopy(original)
        data["blocks"][-1]["right"][name] = value
        reject(data)
    for name, value in [("word", "7f800000"), ("word", None), ("left", []), ("unknown", 3)]:
        data = deepcopy(original)
        data["blocks"][0][name] = value
        reject(data)
    raw = json.dumps(original).encode()
    reject(b'{"version":1,' + raw[1:])
    reject(raw.replace(b'"scale":', b'"scale":0, "scale":', 1))
    reject(raw.ljust(MAX_BYTES+1))
    reject(b"\xff")
    reject(b"["*6000)
    print(f"Rejected {count} malformed observations without issuing a proof.")


def replay(folder):
    accepted = ROOT / "examples/narrow-above.json"
    tie = ROOT / "examples/narrow-tie.json"
    failed = ROOT / "examples/narrow-below.json"
    a, b, fault = (json.loads(path.read_bytes()) for path in (accepted, tie, failed))
    assert a["blocks"][:2] == fault["blocks"][:2]
    assert a["blocks"][2]["right"] == fault["blocks"][2]["right"]
    assert a["blocks"][2]["left"]["scale"] == fault["blocks"][2]["left"]["scale"]
    bits = [int(row["blocks"][2]["left"]["codes"], 16) for row in (a, fault)]
    assert bits[0] ^ bits[1] == 1 << 127
    assert a["accumulator"] == fault["accumulator"] == "3f803000"
    assert a["output"] == fault["output"] == "3c02"
    assert b["output"] == b["comparison"] == "8400"
    assert fault["comparison"] == "3c01"

    def mismatch(path, proof):
        before = proof.read_bytes()
        call(path, "--verify", proof, status=2, reason=b"certificate mismatch")
        assert proof.read_bytes() == before

    proofs = []
    for i, path in enumerate((accepted, tie, failed)):
        status = int(path == failed)
        proof = folder / f"case{i}.lean"
        expected = call(path, "--write", proof, status=status)
        source = proof.read_bytes()
        assert hashlib.sha256(path.read_bytes()).hexdigest().encode() in source
        assert (b"Record.double_error rejected" if status else b"Record.sound checked") in source
        assert expected["accepted"] == (status == 0)
        assert expected["direct"] == ("3c02", "8400", "3c01")[i]
        assert expected["residual"] == dict(coefficient=(1, 0, -1)[i], exponent=(-25, 0, -25)[i])
        if status:
            assert expected["error"] == "double_rounding"
            assert expected["detail"] == dict(lower=15361, magnitudeSteps=1)
        assert call(path, status=status) == expected
        copy = folder / f"case{i}.json"
        copy.write_bytes(path.read_bytes())
        assert call(copy, "--verify", proof, status=status) == expected
        copy.write_bytes(path.read_bytes()+b"\n")
        mismatch(copy, proof)
        other = folder / f"extra{i}.lean"
        assert call(copy, "--write", other, status=status) == expected
        assert other.read_bytes() != source
        mismatch(path, other)
        assert call(copy, "--verify", other, status=status) == expected
        proofs.append(proof)

    for i, path in enumerate((accepted, tie, failed)):
        for j, proof in enumerate(proofs):
            if i != j:
                mismatch(path, proof)
    altered, marker = folder / "altered.lean", folder / "executed"
    for path, proof in zip((accepted, tie, failed), proofs, strict=True):
        source = proof.read_bytes()
        altered.write_bytes(source[:-1])
        mismatch(path, altered)
        altered.write_bytes(source + f'\n#eval IO.FS.writeFile "{marker}" "ran"\n'.encode())
        mismatch(path, altered)
        assert not marker.exists()

    probe = folder / "probe.json"

    def check(data, expected):
        probe.write_text(json.dumps(data))
        result = call(probe, status=int(expected is not None))
        assert result["error"] == expected
        return result

    bad = deepcopy(a)
    bad["blocks"][0]["word"] = "3f800001"
    assert check(bad, "inexact_block")["detail"]["block"] == 0
    assert check(dict(a, accumulator="3f803001"), "wrong_accumulator")["detail"]["expected"] == "3f803000"
    assert check(dict(a, output="3c01"), "wrong_cast")["detail"]["expected"] == "3c02"
    assert check(dict(a, comparison="3c01"), "wrong_comparison")["detail"]["expected"] == "3c02"
    # The edited record has the same numeric observations. It still needs
    # its own certificate because a source E2M1 negative zero became +0.
    zero = deepcopy(a)
    zero["blocks"][2]["left"]["codes"] = zero["blocks"][2]["left"]["codes"].replace("8", "0")
    check(zero, None)
    mismatch(probe, proofs[0])

    def one(x, y, sx, sy, w):
        return dict(left=dict(scale=sx, codes=x+"0"*31),
                    right=dict(scale=sy, codes=y+"0"*31), word=w)

    # Lower endpoint even, opposite direction to the recorded failure.
    low = [one("2", "2", 127, 127, "3f800000"),
           one("2", "2", 116, 127, "3a000000"), one("2", "2", 102, 127, "33000000")]
    even = dict(a, blocks=low, accumulator="3f801000", output="3c00", comparison="3c01")
    assert check(even, "double_rounding")["detail"]["lower"] == 0x3C00
    negative = one("a", "2", 0, 105, "80000001")
    tiny = dict(a, blocks=[negative], accumulator="80000001", output="8000", comparison="8000")
    check(tiny, None)
    check(dict(tiny, output="0000"), "wrong_cast")
    neutral = one("0", "0", 254, 254, "00000000")
    many = dict(a, blocks=a["blocks"]+[neutral]*(MAX_BLOCKS-3))
    assert check(many, None)["blocks"] == MAX_BLOCKS
    half_overflow = one("2", "2", 143, 127, "47800000")
    high = dict(a, blocks=[half_overflow], accumulator="47800000")
    assert check(high, "wrong_cast")["detail"]["expected"] is None
    # Two exact 2^127 blocks overflow binary32 on addition.
    high = dict(a, blocks=[one("2", "2", 254, 127, "7f000000")]*2)
    assert check(high, "wrong_accumulator")["detail"]["expected"] is None
    massive = one("7", "7", 254, 254, "7f7fffff")
    assert check(dict(a, blocks=[massive]), "inexact_block")["direct"] is None
    malformed(folder, a)
    print("Replayed three recordings, six crossed proofs, all verdict classes and zero/overflow cases.")


if __name__ == "__main__":
    adjacent()
    with TemporaryDirectory() as work:
        randomized(Path(work))
        replay(Path(work))
