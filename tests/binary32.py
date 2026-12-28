"""Check binary32 word conversion using Python's struct decoder and exact ratios."""
import json
import math
import random
import struct
import subprocess
from fractions import Fraction

from floating import BASE, FP8, INT8, PROFILES, batch, code, pack, profile
from reference import MX, UNIT, run


def scalar_value(w):
    return struct.unpack(">f", w.to_bytes(4, "big"))[0]


def ticks(v):
    n, d = v.as_integer_ratio()
    return n * UNIT // d


def sat_code(k, s, w):
    v = scalar_value(w)
    if math.isnan(v):
        return {"e4m3": 127, "e5m2": 126}.get(k, 0)
    if k in INT8:
        if math.isinf(v):
            return (INT8[k] if v < 0 else 127) & 255
        q = round(Fraction(ticks(v), 1 << (s + 16)))
        return max(INT8[k], min(127, q)) & 255
    grid = BASE[k]
    if math.isinf(v):
        idx = len(grid) - 1
    else:
        x = abs(ticks(v))
        idx = min(range(len(grid)), key=lambda i: (abs(x - (grid[i] << s)), i % 2))
    return code(k, idx, w >> 31)


def check_block(send, k, words):
    data = send("encode32", k, *(f"{w:08x}" for w in words))
    words = words + [0] * (32-len(words))
    xs = list(map(scalar_value, words))
    if not all(map(math.isfinite, xs)):
        scale, adj = 255, None
        codes = [0] * 32
    else:
        inputs = list(map(ticks, xs))
        opts = [profile(k, inputs, adj) for adj in (0, 1)]
        adj = min(range(2), key=lambda i: int(opts[i]["sse_ticks2"]))
        scale = opts[adj]["scale_byte"]
        codes = [sat_code(k, scale, w) for w in words]
    expected = dict(scale_byte=scale, adjustment=adj, codes=codes, packed=pack(k, codes))
    assert data == expected, (k, words, data, expected)


def check_words(send):
    limits = [0, 1, 0x007fffff, 0x00800000, 0x00800001, 0x3f800000,
              0x7f7fffff, 0x7f800000, 0x7fc00000, 0x7f800001]
    limits += [w | 0x80000000 for w in limits]
    rng = random.Random(32)
    words = limits + [rng.getrandbits(32) for _ in range(512)]
    scalars = blocks = 0
    for k in PROFILES:
        for s in (0, 1, 127, 128, 254):
            actual = send("round", k, s, "sat", "f32", *(f"0x{w:08X}" for w in words))
            assert actual == [sat_code(k, s, w) for w in words]
            scalars += len(words)
        for xs in ([0, 0x80000000], [1, 0x80000001, 0x007fffff], [0x7f7fffff, 0xff7fffff],
                   [0x3f800000, 0x80000000, 1, 0x80000001],
                   [0xbfff8000, 0x3c200000], [0xff7fffff], [0x7f7fffff]):
            check_block(send, k, xs)
            blocks += 1
        for i in range(32):
            xs = [0x3f800000] * 32
            xs[i] = (0x7f800000, 0xff800000, 0x7fc00000, 0xff800001)[i % 4]
            check_block(send, k, xs)
            blocks += 1
        for _ in range(12):
            xs = [rng.randrange(0x7f800000) | (rng.getrandbits(1) << 31) for _ in range(32)]
            check_block(send, k, xs)
            blocks += 1
    print(f"Checked {scalars:,} scalar words and {blocks} binary32 blocks.")


def check_int8_fields(send):
    """Probe direct binary32 field extraction and the right-shift boundaries."""
    fractions = (0, 1, 0x3fffff, 0x400000, 0x400001, 0x7effff, 0x7f0000, 0x7fffff)
    scalars = blocks = 0
    for k in INT8:
        for s in range(255):
            exponents = {0, 1, 254, 255, *(s+17-gap for gap in (0, 1, 15, 16, 17, 18, 23, 24, 25))}
            words = [(sign << 31) | (e << 23) | f for e in sorted(exponents) if 0 <= e <= 255
                     for f in fractions for sign in (0, 1)]
            got = send("round", k, s, "sat", "f32", *(f"{w:08x}" for w in words))
            assert got == [sat_code(k, s, w) for w in words], (k, s)
            scalars += len(words)
            # Just below the next binade, adjustment can avoid positive saturation.
            check_block(send, k, [(s << 23) | 0x7fffff, 0x80000000])
            blocks += 1
        for f in fractions:
            check_block(send, k, [f, f | 0x80000000])
            blocks += 1
    print(f"Checked {scalars:,} direct INT8 field conversions and {blocks} exponent-edge blocks.")


def check_cli():
    assert json.loads(run("round", "e5m2", 127, "nonsat", "f32", "80000000", "7f800000")) == [128, 124]
    for arg in ["", "7f8", "000000000", "7fc0000g", "-0000001", "0x7f80000", "fffffffff"]:
        p = subprocess.run([MX, "encode32", "e3m2", arg], capture_output=True)
        assert p.returncode == 2 and not p.stdout
    p = subprocess.run([MX, "encode32", "e5m2", *(["00000000"] * 33)], capture_output=True)
    assert p.returncode == 2 and not p.stdout
    for k in set(PROFILES) - set(FP8):
        p = subprocess.run([MX, "round", k, "127", "nonsat", "f32", "00000000"], capture_output=True)
        assert p.returncode == 2 and not p.stdout


if __name__ == "__main__":
    with batch() as command:
        check_words(command)
        check_int8_fields(command)
    check_cli()
