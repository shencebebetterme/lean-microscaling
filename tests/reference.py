"""Black-box checks. Use exact rationals and search the entire E2M1 codebook."""
import csv
import json
import random
import subprocess
from fractions import Fraction
from pathlib import Path

MX = Path(__file__).resolve().parents[1] / ".lake/build/bin/mx"
UNIT = 1 << 149
MAX32 = ((1 << 24) - 1) << 104
FORMATS = {"e5m2": 8, "e4m3": 8, "e3m2": 6, "e2m3": 6, "e2m1": 4, "int8": 8}
GRID = [Fraction(m, 2) for m in (0, 1, 2, 3, 4, 6, 8, 12)]


def run(*args):
    return subprocess.check_output([MX, *map(str, args)], text=True)


def decode(fmt, code, scale, symmetric=False):
    if scale == 255:
        return "NaN"
    if fmt == "int8":
        if symmetric and code == 128:
            return "unused"
        scalar = Fraction(int.from_bytes(bytes([code]), "big", signed=True), 64)
    else:
        e, m = int(fmt[1]), int(fmt[3])
        sign, payload = divmod(code, 1 << (e + m))
        exp, mantissa = divmod(payload, 1 << m)
        if fmt == "e5m2" and exp == 31:
            return "NaN" if mantissa else ("-Inf" if sign else "+Inf")
        if fmt == "e4m3" and payload == 127:
            return "NaN"
        if sign and not payload:
            return "-0"
        bias = (1 << (e - 1)) - 1
        mant = Fraction(mantissa, 1 << m) + int(exp != 0)
        scalar = (-1)**sign * mant * Fraction(2)**((exp or 1) - bias)
    ticks = scalar * Fraction(2)**(scale - 127) * UNIT
    assert ticks.denominator == 1
    return str(ticks)


def tables():
    count = 0
    for fmt, width in FORMATS.items():
        for s in (0, 1, 126, 127, 128, 254, 255):
            for flags in ([(), ("symmetric",)] if fmt == "int8" else [()]):
                rows = list(csv.DictReader(run("table", fmt, s, *flags).splitlines()))
                assert len(rows) == 1 << width
                for i, row in enumerate(rows):
                    expected = decode(fmt, i, s, bool(flags))
                    assert row == {"code": str(i), "ticks": expected}, (fmt, s, i, row, expected)
                count += len(rows)
    return count


def profile(nums, shift, adj):
    xs = [Fraction(x, 1 << shift) for x in nums] + [Fraction(0)] * (32 - len(nums))
    peak = max(map(abs, xs))
    e = peak.numerator.bit_length() - peak.denominator.bit_length() if peak else 0
    exponent = max(-127, min(127, e - 2 + adj)) if peak else 0
    scale = Fraction(2)**exponent
    codes, values, errors = [], [], []
    for x in xs:
        c = min(range(8), key=lambda j: (abs(abs(x) - scale * GRID[j]), j % 2))
        codes.append(c + 8 * (x < 0))
        q = (-1 if x < 0 else 1) * scale * GRID[c]
        values.append(str(q * UNIT))
        errors.append(abs(x - q) * UNIT)
    limit = scale * UNIT * (Fraction(1, 2) if adj else 2)
    assert max(errors) <= limit
    return dict(adjustment=adj, scale_byte=127 + exponent, scale_exponent=exponent,
                packed=[a | b << 4 for a, b in zip(codes[::2], codes[1::2])],
                reconstructed_ticks=values, error_bound_ticks=str(limit),
                sse_ticks2=str(sum(e*e for e in errors)))


def check(nums, shift):
    result = json.loads(run("analyze", shift, *nums))
    profiles = [profile(nums, shift, a) for a in (0, 1)]
    best = min(range(2), key=lambda a: int(profiles[a]["sse_ticks2"]))
    assert result == dict(best_adjustment=best, profiles=profiles), (shift, nums, result)
    return profiles[best]


def check_dot(x, y, shift):
    a, b = check(x, shift), check(y, shift)
    out = json.loads(run("dot", shift, *x, *y))
    assert out["adjustments"] == [a["adjustment"], b["adjustment"]]
    exact = sum(u*v for u, v in zip(x, y)) << (298 - 2*shift)
    quant = sum(int(u)*int(v) for u, v in zip(a["reconstructed_ticks"], b["reconstructed_ticks"]))
    assert int(out["exact_ticks2"]) == exact
    assert int(out["quantized_ticks2"]) == quant
    assert abs(exact - quant) <= int(out["error_bound_ticks2"])


def main():
    count = tables()
    for shift, nums in [(0, [0]), (149, [-1, 1]), (0, [MAX32, -MAX32]), (1, [15] + [1]*31)]:
        check(nums, shift)
    # Each midpoint, with a neighbor on either side and both signs at S = 1.
    for delta in (-1, 0, 1):
        check([48] + [sign * (n + delta) for sign in (-1, 1)
                      for n in (2, 6, 10, 14, 20, 28, 40)], 3)
    rng = random.Random(0xE2_01)
    for shift in (0, 2, 64, 127, 149):
        for bits in (1, 8, 32, 126 + shift):
            x, y = [[rng.randrange(-(1 << bits), 1 << bits) for _ in range(32)] for _ in range(2)]
            check_dot(x, y, shift)
    for args in [("table", "int8", 256), ("table", "bad", 0), ("table", "e2m1", 1, "symmetric"),
                 ("analyze", 0), ("analyze", 0, *range(33)), ("analyze", 150, 0),
                 ("analyze", 0, MAX32 + 1), ("analyze", 0, "nan"), ("dot", 0, *range(63))]:
        assert subprocess.run([MX, *map(str, args)], stderr=subprocess.PIPE).returncode == 2
    print(f"Checked {count} decoder rows, 47 blocks, 20 dots and 9 invalid inputs.")


if __name__ == "__main__":
    main()
