"""Independent integer oracle for the generic MXFP4 × Q8_0 backend."""
import random
import struct
import subprocess
from collections import Counter
from itertools import product
from pathlib import Path

from floating import batch
from reference import MX

POLICIES = ("split", "fused")


def pulse(scale=128, q=1, code=1, lane=0, delta=0x3c00):
    """A single nonzero coefficient at a chosen logical lane."""
    x = bytearray(17)
    x[0] = scale
    x[1 + lane % 16] = code << (4 if lane >= 16 else 0)
    y = bytearray(34)
    struct.pack_into("<H", y, 0, delta)
    y[2 + lane] = q & 255
    return bytes(x), bytes(y)


CANCELLATION = [pulse(152), pulse(), pulse(152, -1)]
CONTRACTION = [
    pulse(118),
    (bytes([128] + [7]*12 + [1] + [0]*3),
     bytes([1, 60] + [127]*11 + [20, 1] + [0]*19)),
]
EXTREME = bytes([128] + [255]*16), bytes([0, 60] + [128]*32)
TINY = pulse(2, 2, delta=1)


def cases():
    """Generate raw operand pairs, independent of any quantization algorithm."""
    yield CANCELLATION
    yield [CANCELLATION[i] for i in (0, 2, 1)]
    yield CONTRACTION
    yield [TINY]
    yield [EXTREME]
    yield [pulse(254, delta=0x4400)]  # combined scale overflows
    yield [pulse(254, 4)]  # product overflows
    yield [pulse(254, 2)] * 2  # second addition overflows
    yield [pulse(254, -2), pulse(254, 4)]  # succeeds when fused
    # 12,291 × 1,365 = 2**24 - 1. Reach the largest finite float exactly,
    # then probe both sides of the overflow midpoint and the tie itself.
    for sign in (1, -1):
        last = (bytes([242] + [7]*8 + [1] + [0]*7),
                struct.pack("<H", 0x3d55) + bytes([127*sign & 255]*8 + [99*sign & 255] + [0]*23))
        for delta in (0x3bff, 0x3c00, 0x3c01):
            yield [last, pulse(231, sign, delta=delta)]
    # Every nibble in every position, including the two zeros.
    for lane, code in product(range(32), range(16)):
        yield [pulse(128, -128, code, lane)]
    for q in range(-128, 128):
        yield [pulse(128, q, 15)]
    # Every binary16 exponent, endpoints and both signs, including signed zero.
    for sign, e, m in product((0, 1), range(31), (0, 1, 511, 1023)):
        delta = sign << 15 | e << 10 | m
        yield [pulse(128, 1, 1, 31, delta)]
    # Subnormal scale ties, including both tie directions.
    for scale, delta in product(range(5), range(1, 34)):
        yield [pulse(scale, -3, delta=delta)]
    rng = random.Random(0x663332)

    def block(scale):
        delta = rng.randrange(31744) | rng.randrange(2) << 15
        x = bytes([scale]) + bytes(rng.randrange(256) for _ in range(16))
        y = struct.pack("<H", delta) + bytes(rng.randrange(256) for _ in range(32))
        return x, y

    for scale in range(255):
        yield [block(scale)]
    for _ in range(200):
        base = rng.randrange(0, 215)
        yield [block(base + rng.randrange(16)) for _ in range(rng.randrange(2, 10))]
    # One long dot with many different magnitudes and different rounding stages.
    yield [block(rng.randrange(225)) for _ in range(256)]


def rounded(x):
    """Round in units of 2**-152 by discarding low bits, ties to even."""
    step = 1 << max(3, abs(x).bit_length() - 24)
    q, residue = divmod(abs(x), step)
    if 2*residue > step or (2*residue == step and q & 1):
        q += 1
    y = q * step
    if y >= 1 << 280:
        raise OverflowError
    return (-y if x < 0 else y), (step // 2 if residue else 0)


def scalar(code):
    e, m = divmod(code & 7, 2)
    magnitude = (2 + m) << (e - 1) if e else m
    return -magnitude if code & 8 else magnitude


def exact_parts(x, y):
    delta = int(struct.unpack("<e", y[:2])[0] * 2**24)
    q = struct.unpack("32b", y[2:])
    weights = [scalar(b & 15) for b in x[1:]] + [scalar(b >> 4) for b in x[1:]]
    return delta << x[0], sum(a*b for a, b in zip(weights, q))


def oracle(ps, policy):
    words = []
    bound = total = ideal = 0
    for i, (x, y) in enumerate(ps):
        d, n = exact_parts(x, y)
        ideal += d*n
        try:
            stage = "scale"
            f, charge = rounded(d)
            bound += abs(n) * charge
            term = n * f
            if policy == "split":
                stage = "product"
                term, charge = rounded(term)
                bound += charge
            stage = "accumulation"
            total, charge = rounded(term + total)
            bound += charge
        except OverflowError:
            return words, dict(valid=False, index=i, reason="overflow", stage=stage)
        # Once rounded, this value is exactly representable in both binary64 and binary32.
        words.append(struct.pack(">f", total * 2.0**-152).hex())
    assert abs(ideal - total) <= bound
    return words, dict(valid=True, word=words[-1], blocks=len(ps), unit_exponent=-152,
                       ideal=str(ideal), rounded=str(total), abs_error=str(abs(ideal-total)),
                       bound=str(bound))


def dot_args(ps, policy):
    return ["ggml-dot", policy, *(b.hex() for p in ps for b in p)]


def trace_args(ps, policy, words):
    assert len(ps) == len(words)
    return ["ggml-check", policy, *(a for (x, y), w in zip(ps, words)
                                   for a in (x.hex(), y.hex(), w))]


def differential(send):
    counts = Counter()
    for ps in cases():
        for policy in POLICIES:
            words, expected = oracle(ps, policy)
            actual = send(*dot_args(ps, policy))
            assert actual == expected, (ps, policy, actual, expected)
            counts[expected.get("stage", "finite")] += 1
            # On overflow, observations for that block and beyond are ignored.
            words += ["ffffffff"] * (len(ps) - len(words))
            assert send(*trace_args(ps, policy, words)) == expected
    assert set(counts) == {"scale", "product", "accumulation", "finite"}
    print(f"Checked {sum(counts.values()):,} GGML dots and traces against integer rounding "
          f"({counts['finite']:,} finite).", flush=True)


def reject_corruption(send):
    # The final word alone cannot detect a wrong, subsequently cancelled prefix.
    ps = CANCELLATION
    words, result = oracle(ps, "split")
    assert result["word"] == "00000000" and result["ideal"] == str(1 << 152)
    for i in range(len(ps)):
        for flipped in (1, 1 << 31, 0x7fc00000):
            damaged = words.copy()
            damaged[i] = f"{int(words[i], 16)^flipped:08x}"
            assert send(*trace_args(ps, "split", damaged)) == dict(
                valid=False, index=i, reason="mismatch", expected=words[i], observed=damaged[i])
    damaged = ["ffffffff"] * len(ps)
    assert send(*trace_args(ps, "split", damaged))["index"] == 0
    for policy, word in zip(POLICIES, ("4684fb36", "4684fb37")):
        words, result = oracle(CONTRACTION, policy)
        assert words[-1] == word
        other = "fused" if policy == "split" else "split"
        assert send(*trace_args(CONTRACTION, other, words))["index"] == 1
        # Uppercase operands and conventional hexadecimal words are accepted.
        args = trace_args(CONTRACTION, policy, ["0x" + w for w in words])
        assert send(*args[:2], *(a.upper() for a in args[2:])) == result
    assert send(*dot_args([TINY], "split"))["abs_error"] == "8"
    assert send(*dot_args([EXTREME], "split"))["ideal"] == str(49152 << 152)
    x, y = pulse(lane=16)
    swapped = bytes([x[0], 1]) + x[2:]
    assert send(*trace_args([(swapped, y)], "split", ["3f800000"]))["expected"] == "00000000"


def check_examples(send):
    path = Path(__file__).resolve().parents[1] / "examples" / "ggml.batch"
    a, b, c, d, e = [send(*line.split()) for line in path.read_text().splitlines()]
    assert a == oracle(CONTRACTION, "split")[1]
    assert b == oracle(CONTRACTION, "fused")[1]
    assert c == dict(valid=False, index=1, reason="mismatch",
                     expected="4684fb36", observed="4684fb37")
    assert d == oracle([TINY], "split")[1]
    assert e == oracle(CANCELLATION, "split")[1]


def reject_malformed():
    _, _, x, y = dot_args([pulse()], "split")
    bad = ["ggml-dot", "ggml-dot split", f"ggml-dot fused {x}", f"ggml-dot fast {x} {y}",
           f"ggml-check split {x} {y}", "ggml-check fused"]
    for a in (x[2:], "00"+x, "ff"+x[2:], "0x"+x, x[:-1]+"g"):
        bad.append(f"ggml-dot split {a} {y}")
    for b in (y[2:], "00"+y, "g"+y[1:], "007c"+y[4:], "00fc"+y[4:], "017c"+y[4:]):
        bad.append(f"ggml-dot fused {x} {b}")
    for w in ("0000000", "fffffffff", "0x00000xyz", "-0000001"):
        bad.append(f"ggml-check split {x} {y} {w}")
    proc = subprocess.run([MX, "batch"], input="\n".join(bad)+"\n", capture_output=True, text=True)
    assert proc.returncode == 2 and proc.stdout.splitlines() == ["null"]*len(bad)
    for args in (bad[3], bad[-1]):
        p = subprocess.run([MX, *args.split()], capture_output=True, text=True)
        assert p.returncode == 2 and not p.stdout
    print(f"Rejected {len(bad)} malformed GGML inputs and detected altered prefix traces.")


if __name__ == "__main__":
    with batch() as send:
        differential(send)
        reject_corruption(send)
        check_examples(send)
    reject_malformed()
