"""Exact MXFP checks and shared independent oracles for all seven profiles."""
import csv
import json
import random
import subprocess
from contextlib import contextmanager
from fractions import Fraction
from itertools import product

from reference import FORMATS, MAX32, MX, UNIT, decode, run

# Finite endpoint, maximum exponent and minimum positive value (as a fraction).
PARAMS = {
    "e2m1": (7, 2, Fraction(1, 2)),
    "e2m3": (31, 2, Fraction(1, 8)),
    "e3m2": (31, 4, Fraction(1, 16)),
    "e4m3": (126, 8, Fraction(1, 512)),
    "e5m2": (123, 15, Fraction(1, 65536)),
}
FP8 = ("e4m3", "e5m2")
INT8 = {"int8": -128, "int8-symmetric": -127}
PROFILES = (*PARAMS, *INT8)
# Use the field-by-field Python decoder, independent of the Lean positive grid.
BASE = {k: [int(decode(k, i, 0)) for i in range(last + 1)]
        for k, (last, _, _) in PARAMS.items()}


@contextmanager
def batch():
    with subprocess.Popen([MX, "batch"], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          text=True, bufsize=1) as proc:
        def send(*args):
            print(" ".join(map(str, args)), file=proc.stdin, flush=True)
            return json.loads(proc.stdout.readline())
        yield send
        proc.stdin.close()
        assert proc.wait() == 0


def code(k, i, negative):
    return i + ((1 << (FORMATS[k] - 1)) if negative else 0)


def scalar_cases(send, case):
    """Every finite code and three probes around every adjacent midpoint."""
    k, s, mode = case
    grid = [n << s for n in BASE[k]]
    probes = [(0, 0)]
    for negative in (False, True):
        sign = -1 if negative else 1
        probes.append((sign, code(k, 0, negative)))  # strictly below the first midpoint
        for i in range(1, len(grid)):
            probes.append((sign * grid[i], code(k, i, negative)))
            lo, hi = grid[i-1], grid[i]
            assert (lo + hi) % 2 == 0
            mid = sign * ((lo + hi) // 2)
            for delta, pick in [(-1, i-1), (0, i - i % 2), (1, i)]:
                probes.append((mid + sign * delta, code(k, pick, negative)))
        last = code(k, len(grid)-1, negative)
        overflow = last
        if mode == "nonsat":
            overflow = 127 if k == "e4m3" else code(k, 124, negative)
        if k in FP8:
            # Independently check the two format-specific boundary conventions.
            threshold = (464 if k == "e4m3" else 61440) << (s + 22)
            tie = last if k == "e4m3" else overflow
            for delta, pick in [(-1, last), (0, tie), (1, overflow)]:
                probes.append((sign * (threshold + delta), pick))
        probes.append((sign * (1 << 320), overflow))
    if k in FP8:
        nan = 127 if k == "e4m3" else 126
        infs = [code(k, len(grid)-1, b) for b in (False, True)]
        if mode == "nonsat":
            infs = [127, 127] if k == "e4m3" else [124, 252]
        probes.extend(zip(["nan", "inf", "-inf"], [nan, *infs]))
    got = send("round", k, s, mode, 149, *(x for x, _ in probes))
    assert len(got) == len(probes)
    for (x, expected), actual in zip(probes, got):
        assert actual == expected, (case, x, expected, actual)
    return len(probes)


def pack(k, codes):
    """Concatenate the lanes as one little-endian integer."""
    width = 8 if k in INT8 else FORMATS[k]
    bits = sum(c << (i * width) for i, c in enumerate(codes))
    return list(bits.to_bytes(4 * width, "little"))


def integer_profile(k, xs, adj):
    """Enumerate signed coefficients. Maximize the error at interval endpoints
    and every midpoint in the signed interval, independent of Lean's formula.
    """
    lo, hi = min(0, *xs), max(0, *xs)
    peak = max(-lo, hi)
    raw = peak.bit_length() - 1 - 149 + adj
    exp = max(-127, min(127, raw)) if peak else 0
    scale = 127 + exp
    step = int(decode("int8", 1, scale))
    grid = range(INT8[k], 128)

    def nearest(x):
        return min(grid, key=lambda z: (abs(x - z * step), z % 2))

    qs = [nearest(x) for x in xs]
    values = [q * step for q in qs]
    bound = max(abs(x - nearest(x) * step) for x in (lo, hi))
    for q in range(INT8[k], 127):
        midpoint = (q * step + (q + 1) * step) // 2
        if lo <= midpoint <= hi:
            bound = max(bound, midpoint - q * step)
    errors = [abs(x-y) for x, y in zip(xs, values)]
    assert max(errors) <= bound < step
    if adj and raw <= 127:
        assert bound <= step // 2
    return dict(adjustment=adj, scale_byte=scale, scale_exponent=exp,
                packed=[q & 255 for q in qs], reconstructed_ticks=list(map(str, values)),
                error_bound_ticks=str(bound), sse_ticks2=str(sum(e*e for e in errors)))


def profile(k, xs, adj):
    if k in INT8:
        return integer_profile(k, xs, adj)
    last, max_exp, _ = PARAMS[k]
    peak = max(map(abs, xs))
    e = peak.bit_length() - 1 - 149 - max_exp + adj
    s = 127 + max(-127, min(127, e)) if peak else 127
    grid = [n << s for n in BASE[k]]
    values, codes = [], []
    for x in xs:
        i = min(range(last + 1), key=lambda j: (abs(abs(x) - grid[j]), j % 2))
        codes.append(code(k, i, x < 0))
        values.append(-grid[i] if x < 0 else grid[i])
    # On [0,peak] the extrema are at the endpoint or at one of the
    # midpoints. Scan *all* such midpoints independently of the Lean shortcut.
    top = 1 << (max_exp + s + 22)
    end_error = min(abs(peak - t) for t in grid)
    gaps = [(b-a)//2 for a, b in zip(grid, grid[1:]) if a+b <= 2*peak]
    bound = max([end_error, *gaps])
    assert max(abs(x-y) for x, y in zip(xs, values)) <= bound
    uniform = (top >> (int(k[3])+2)) if adj else 2*top - grid[-1]
    assert bound <= uniform
    return dict(adjustment=adj, scale_byte=s, scale_exponent=s-127, packed=pack(k, codes),
                reconstructed_ticks=list(map(str, values)), error_bound_ticks=str(bound),
                sse_ticks2=str(sum((x-y)**2 for x, y in zip(xs, values))))


def check_block(send, k, shift, nums):
    xs = [n << (149 - shift) for n in nums] + [0] * (32 - len(nums))
    profiles = [profile(k, xs, adj) for adj in (0, 1)]
    best = min(range(2), key=lambda i: int(profiles[i]["sse_ticks2"]))
    actual = send("analyze", k, shift, *nums)
    assert actual == dict(best_adjustment=best, profiles=profiles), (k, shift, nums, actual)
    return xs, profiles[best]


def coefficient(k, i):
    return int(Fraction(BASE[k][i], 1 << 22) / PARAMS[k][2])


def width(a, b):
    def cap(k):
        return -INT8[k] if k in INT8 else coefficient(k, -1)
    return (32 * cap(a) * cap(b)).bit_length() + 1


def quantum(k):
    return Fraction(1, 64) if k in INT8 else PARAMS[k][2]


def check_packed(send, a, b, x, y):
    sx, sy = x["scale_byte"], y["scale_byte"]
    out = send("packed-dot", a, b, sx, sy, *x["packed"], *y["packed"])
    exact = sum(int(u)*int(v) for u, v in zip(x["reconstructed_ticks"], y["reconstructed_ticks"]))
    scale = quantum(a) * quantum(b) * (1 << (sx + sy + 44))
    assert out == dict(accumulator_bits=width(a, b), coefficient_sum=str(exact / scale),
                       dot_ticks2=str(exact)), (a, b, out, exact)
    return exact


def check_pair(send, a, b, case):
    shift, x, y = case
    xs, p = check_block(send, a, shift, x)
    ys, q = check_block(send, b, shift, y)
    quant = check_packed(send, a, b, p, q)
    exact = sum(u*v for u, v in zip(xs, ys))
    ea, eb = int(p["error_bound_ticks"]), int(q["error_bound_ticks"])
    bound = sum(abs(u) * eb + abs(v) * ea + ea * eb for u, v in zip(xs, ys))
    assert abs(exact - quant) <= bound
    formats = [a] if a == b else [a, b]
    actual = send("dot", *formats, shift, *x, *y)
    assert actual == dict(accumulator_bits=width(a, b),
                          adjustments=[p["adjustment"], q["adjustment"]],
                          exact_ticks2=str(exact), quantized_ticks2=str(quant),
                          error_bound_ticks2=str(bound)), (a, b, actual)


def full_block(k, s, negative):
    if k in INT8:
        raw = (INT8[k] if negative else 127) & 255
        ticks = int(decode("int8", raw, s, k == "int8-symmetric"))
        return dict(scale_byte=s, packed=[raw] * 32, reconstructed_ticks=[ticks] * 32)
    i = PARAMS[k][0]
    ticks = (-1 if negative else 1) * (BASE[k][i] << s)
    return dict(scale_byte=s, packed=pack(k, [code(k, i, negative)] * 32),
                reconstructed_ticks=[ticks] * 32)


def check_widths(send):
    rows = list(csv.DictReader(run("widths").splitlines()))
    assert list(rows[0]) == ["left/right", *PROFILES]
    assert [row["left/right"] for row in rows] == list(PROFILES)
    for row in rows:
        a = row["left/right"]
        for b in PROFILES:
            assert int(row[b]) == width(a, b)
            check_packed(send, a, b, full_block(a, 254, True), full_block(b, 254, True))
            check_packed(send, a, b, full_block(a, 254, False), full_block(b, 254, False))
            check_packed(send, a, b, full_block(a, 0, False), full_block(b, 254, True))


def check_sharp(send):
    # At the minimum scale we can expose every interval by selecting a
    # small peak. Lane 1 witnesses the largest loss for that exact peak.
    count = 0
    for k, grid in BASE.items():
        ceiling = 1 << (23 + PARAMS[k][1])
        mids = [(a+b)//2 for a, b in zip(grid, grid[1:])]
        peaks = {0, 1, *grid, ceiling-1, *(m+d for m in mids for d in (-1, 0, 1))}
        for p in sorted(peaks):
            candidates = [p] + [m for m in mids if m <= p]
            witness = max(candidates, key=lambda x: min(abs(x-y) for y in grid))
            result = send("analyze", k, 149, p, -witness)["profiles"][0]
            assert result["scale_byte"] == (127 if p == 0 else 0), (k, p, result)
            seen = abs(witness + int(result["reconstructed_ticks"][1]))
            exact = min(abs(witness-y) for y in grid)
            assert int(result["error_bound_ticks"]) == seen == exact, (k, p, witness, result)
            count += 1
    print(f"Checked {count:,} attained peak-dependent error bounds.", flush=True)


def check_bad():
    cases = [
        ["round", "e3m2", 127, "nonsat", 0, 1],
        ["round", "e4m3", 255, "sat", 0, 1],
        ["round", "e4m3", 127, "sat", 150, 1],
        ["round", "e5m2", 127, "other", 0, 1],
        ["round", "e5m2", 127, "sat", 0],
        ["analyze", "int8-unknown", 0, 1],
        ["analyze", "e5m2", 0, *range(33)],
        ["analyze", "e2m3", 0, -MAX32 - 1],
        ["dot", "e2m1", "e5m2", 0, *range(63)],
        ["packed-dot", "e2m3", "e4m3", 255, 0, *([0] * 56)],
        ["packed-dot", "e3m2", "e2m1", 0, 0, *([0] * 39)],
        ["packed-dot", "e3m2", "e2m1", 0, 0, *([0] * 41)],
        ["packed-dot", "e3m2", "e2m1", 0, 0, *([0] * 39), 256],
    ]
    for k in FP8:
        for i in range(PARAMS[k][0]+1, 128):
            for neg in (True, False):
                cases.append(["packed-dot", k, k, 127, 127, *([0] * 63), code(k, i, neg)])
    for args in cases:
        proc = subprocess.run([MX, *map(str, args)], capture_output=True)
        assert proc.returncode == 2 and not proc.stdout, (args, proc)
    proc = subprocess.run([MX, "batch"], input="round e4m3 127 nonsat 0 464 465\nbad\nround e5m2 127 sat 0 61440\n",
                          capture_output=True, text=True)
    assert proc.returncode == 2 and proc.stdout.splitlines() == ["[126,127]", "null", "[123]"]
    return len(cases)


def main(send):
    check_widths(send)
    check_sharp(send)
    rng = random.Random(0xF6F8)
    for k in PARAMS:
        for shift, block in [(0, [0]), (149, [1, -1]), (0, [MAX32, -MAX32]),
                             (1, [15] + [1]*31), (0, [57344]*32)]:
            check_block(send, k, shift, block)
    for a, b in product(PARAMS, repeat=2):
        for shift, bits in [(5, 12), (149, 25), (0, 127)]:
            x, y = [[rng.randrange(-(1 << bits), 1 << bits) for _ in range(32)] for _ in range(2)]
            check_pair(send, a, b, (shift, x, y))
    bad = check_bad()
    print(f"Checked 175 FP blocks, 75 FP dots, 222 packed dots, 49 widths and {bad} invalid inputs.",
          flush=True)
    cases = [(k, s, mode) for k in PARAMS for s in range(255)
             for mode in (["sat", "nonsat"] if k in FP8 else ["sat"])]
    probes = sum(scalar_cases(send, case) for case in cases)
    print(f"Checked {probes:,} scalar probes over all 255 finite UE8M0 scales.")


if __name__ == "__main__":
    with batch() as command:
        main(command)
