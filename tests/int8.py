"""Independent probes for INT8 ties, signed peaks, scale clamps and mixed dots."""
import json
import random
import subprocess
from fractions import Fraction
from itertools import product

from floating import INT8, PROFILES, batch, check_pair, profile
from reference import MAX32, MX, UNIT, run


def coefficient(k, x, d):
    return max(INT8[k], min(127, round(Fraction(x, d))))


def scalars(send):
    count = 0
    for s in range(255):
        d = 1 << (s + 16)
        probes = [q * d for q in range(-128, 128)]
        # Include one interval past each endpoint to exercise saturation.
        probes += [q*d + d//2 + j for q in range(-129, 128) for j in (-1, 0, 1)]
        probes += [-(1 << 320), 1 << 320]
        for k, lower in INT8.items():
            got = send("round", k, s, "sat", 149, *probes, "nan", "-inf", "inf")
            expected = [coefficient(k, x, d) & 255 for x in probes] + [0, lower & 255, 127]
            assert len(got) == len(expected)
            for i, (raw, want) in enumerate(zip(got, expected)):
                assert raw == want, (k, s, i, raw, want)
            assert (128 in got) == (lower == -128)
            count += len(got)
    print(f"Checked {count:,} INT8 scalar probes at all 255 finite scales.", flush=True)


def sharp(send):
    # At scale byte 0 the entire interval [0, 128d) uses that scale by default.
    # Check each grid point, both sides of every midpoint and both clipping tails.
    d = 1 << 16
    peaks = {1, 128*d-1, *(z*d for z in range(1, 128)),
             *(z*d + d//2 + j for z in range(128) for j in (-1, 0, 1))}
    count = 0
    for k, sign, peak in product(INT8, (-1, 1), sorted(peaks)):
        a = sign * peak
        mid = sign * (d//2)
        candidates = [a, mid] if peak >= d//2 else [a]

        def error(x):
            return abs(x - d*coefficient(k, x, d))

        witness = max(candidates, key=error)
        out = send("analyze", k, 149, a, witness)["profiles"][0]
        assert out["scale_byte"] == 0
        observed = abs(witness - int(out["reconstructed_ticks"][1]))
        assert observed == int(out["error_bound_ticks"]) == error(witness), (k, a, out)
        count += 1
    print(f"Checked {count:,} attained one-sided INT8 error bounds.", flush=True)


def compare_ranges(send, xs):
    assert 0 < len(xs) <= 32
    results = {}
    for k in INT8:
        out = send("analyze", k, 149, *xs)
        padded = xs + [0] * (32-len(xs))
        candidates = [profile(k, padded, a) for a in (0, 1)]
        best = min(range(2), key=lambda a: int(candidates[a]["sse_ticks2"]))
        assert out == dict(best_adjustment=best, profiles=candidates), (k, xs, out)
        results[k] = out
    full, sym = results["int8"], results["int8-symmetric"]
    assert full["best_adjustment"] <= sym["best_adjustment"]
    for f, s in zip(full["profiles"], sym["profiles"]):
        assert f["scale_byte"] == s["scale_byte"]
        assert int(f["error_bound_ticks"]) <= int(s["error_bound_ticks"])
        midpoint = -255 * (1 << (s["scale_byte"] + 15))
        assert (f["packed"] != s["packed"]) == (min(xs) <= midpoint)
        assert (int(f["sse_ticks2"]) < int(s["sse_ticks2"])) == (min(xs) < midpoint)
        assert 128 not in s["packed"]
    return full["best_adjustment"], sym["best_adjustment"]


def blocks(send):
    assert compare_ranges(send, [-1022 << 140, 5 << 140]) == (0, 1)
    cases = [[0], [1, -1], [MAX32 * UNIT], [-MAX32 * UNIT], [MAX32 * UNIT, -MAX32 * UNIT]]
    # Cross every power of two, including both scale clamps, from below and above.
    for e in range(22, 277):
        for delta in (-1, 0, 1):
            p = (1 << e) + delta
            cases.append([-p, p//5, -(p//3), p//1024])
    rng = random.Random(0x8F1)
    for _ in range(64):
        p = rng.randrange(1, MAX32 * UNIT)
        cases.append([rng.randint(-p, p) for _ in range(32)])
    for xs in cases:
        compare_ranges(send, xs)
    print(f"Checked {2 * (len(cases)+1):,} INT8 blocks with both scale choices.", flush=True)


def check_optimum(send, k, xs):
    """Brute-force all 255 scales with Python's exact rational nearest-even."""
    def sse(s):
        d = 1 << (s + 16)
        return sum((x - d*coefficient(k, x, d))**2 for x in xs)

    losses = [sse(s) for s in range(255)]
    peak = max(map(abs, xs))
    raw = peak.bit_length() - 1 - 149
    default = 127 + max(-127, min(127, raw)) if peak else 127
    up = 127 + max(-127, min(127, raw+1)) if peak else 127
    # Check global minimality first. Then check the implementation's tie policy.
    out = send("optimize", k, 149, *xs)
    assert int(out["sse_ticks2"]) == min(losses), (k, xs, out)
    s = min([default, up, max(default-1, 0)], key=losses.__getitem__)
    d = 1 << (s+16)
    padded = xs + [0] * (32-len(xs))
    qs = [coefficient(k, x, d) for x in padded]
    lo, hi = min(0, *xs), max(0, *xs)
    candidates = [lo, hi] + [z*d + d//2 for z in range(INT8[k], 127) if lo <= z*d + d//2 <= hi]
    bound = max(abs(x - d*coefficient(k, x, d)) for x in candidates)
    expected = dict(scale_byte=s, scale_exponent=s-127, exponent_delta=s-default,
                    packed=[q & 255 for q in qs], reconstructed_ticks=[str(q*d) for q in qs],
                    error_bound_ticks=str(bound), sse_ticks2=str(losses[s]))
    assert out == expected, (k, xs, out, expected)
    return losses[s], s-default


def global_scales(send):
    rng = random.Random(0x0C08)
    cases = [[0], [-UNIT, UNIT//128], [UNIT] + [UNIT//128]*31, [65*UNIT//64],
             [511*UNIT//256], [-MAX32*UNIT, MAX32*UNIT], [-MAX32*UNIT]]
    # Exercise every finite default scale, including both clamping boundaries.
    for s in range(255):
        d = 1 << (s+16)
        cases.append([-(64*d + rng.randrange(63*d)), rng.randrange(64*d), d//2, 1])
    for _ in range(32):
        p = rng.randrange(1, MAX32*UNIT)
        cases.append([rng.randint(-p, p) for _ in range(32)])
    deltas = {k: set() for k in INT8}
    for xs in cases:
        a, u = check_optimum(send, "int8", xs)
        b, v = check_optimum(send, "int8-symmetric", xs)
        assert a <= b
        deltas["int8"].add(u)
        deltas["int8-symmetric"].add(v)
    assert all(ds == {-1, 0, 1} for ds in deltas.values())
    # Any representable input must return exactly, even if its scale changes.
    for k in INT8:
        for s in (0, 1, 126, 127, 128, 253, 254):
            low = -127 if s == 254 else INT8[k]
            xs = [rng.randint(low, 127) << (s+16) for _ in range(32)]
            assert check_optimum(send, k, xs)[0] == 0
    print(f"Compared {2*len(cases)+14} INT8 optima with exhaustive search over 255 scales.", flush=True)


def mixed(send):
    count = 0
    rng = random.Random(0x8D07)
    for a, b in product(PROFILES, repeat=2):
        if a not in INT8 and b not in INT8:
            continue
        check_pair(send, a, b, (9, [-1022]*32, [-1022]*32))
        check_pair(send, a, b, (9, [-1022, 5] + [0]*30, [0, 512] + [0]*30))
        count += 2
        for shift, maximum in [(5, 4095), (149, (1 << 23)-1), (0, MAX32)]:
            x, y = [[rng.randint(-maximum, maximum) for _ in range(32)] for _ in range(2)]
            check_pair(send, a, b, (shift, x, y))
            count += 1
    print(f"Checked {count} INT8 and mixed dots through numeric and packed commands.", flush=True)


def cli():
    for s in (0, 127, 254, 255):
        assert run("table", "int8-symmetric", s) == run("table", "int8", s, "symmetric")
    for k in ("int8", "int8-full", "int8-asymmetric"):
        assert json.loads(run("round", k, 127, "sat", 7, -255)) == [128]
    assert json.loads(run("round", "int8-symmetric", 127, "sat", 7, -255)) == [129]
    assert json.loads(run("packed-dot", "int8", "int8", 127, 127, *([128]*64))) == dict(
        accumulator_bits=21, coefficient_sum="524288", dot_ticks2=str(128*UNIT**2))
    demo = run("demo", "int8")
    assert "20-bit signed MAC  -524288" in demo and "21-bit signed MAC  524288" in demo
    bad = [["optimize", "e2m1", 0, 1], ["optimize", "int8", 150, 1],
           ["optimize", "int8", 0], ["optimize", "int8-symmetric", 0, *range(33)]]
    for k in INT8:
        bad.extend([["round", k, 127, "nonsat", 0, 1], ["round", k, 255, "sat", 0, -1],
                    ["packed-dot", k, k, 255, 0, *([1]*64)],
                    ["packed-dot", k, k, 0, 255, *([1]*64)],
                    ["packed-dot", k, k, 127, 127, *([1]*63)],
                    ["packed-dot", k, k, 127, 127, *([1]*65)]])
    for i in range(64):
        payload = [0]*64
        payload[i] = 128
        bad.append(["packed-dot", "int8-symmetric", "int8-symmetric", 127, 127, *payload])
    lines = [" ".join(map(str, args)) for args in bad] + ["round int8 127 sat 0 -2"]
    proc = subprocess.run([MX, "batch"], input="\n".join(lines)+"\n", capture_output=True, text=True)
    assert proc.returncode == 2 and proc.stdout.splitlines() == ["null"]*len(bad) + ["[128]"]
    print(f"Checked INT8 aliases, demo, signed wrap and {len(bad)} rejected inputs.")


if __name__ == "__main__":
    with batch() as command:
        scalars(command)
        sharp(command)
        blocks(command)
        global_scales(command)
        mixed(command)
    cli()
