"""External comparisons using NumPy integer rounding and ml_dtypes casts.

Exercise all bfloat16 bit patterns promoted exactly to binary32, plus the
two binary32 neighbors of every relevant midpoint and the midpoint itself.
Only NaN payload/sign differences are canonicalized in the FP8 comparison.
"""
from itertools import product

import ml_dtypes as ml
import numpy as np

from binary32 import ticks
from floating import BASE, FP8, INT8, PROFILES, batch

TYPES = {
    "e2m1": ml.float4_e2m1fn,
    "e2m3": ml.float6_e2m3fn,
    "e3m2": ml.float6_e3m2fn,
    "e4m3": ml.float8_e4m3fn,
    "e5m2": ml.float8_e5m2,
}


def words_for(k, dtype):
    words = np.arange(65536, dtype=np.uint32) << 16
    if k not in FP8:
        # FP4/6 have no NaN. OCP leaves this scalar conversion to the implementation.
        words = words[~np.isnan(words.view(np.float32))]
    grid = np.arange(len(BASE[k]), dtype=np.uint8).view(dtype).astype(np.float32)
    if k in FP8:
        grid = np.append(grid, np.float32(480 if k == "e4m3" else 65536))
    mid = (grid[1:] + grid[:-1]) / 2
    below = np.nextafter(mid, np.float32(-np.inf))
    above = np.nextafter(mid, np.float32(np.inf))
    probes = np.concatenate((below, mid, above))
    return np.unique(np.concatenate((words, probes.view(np.uint32), (-probes).view(np.uint32))))


def compare(send, k, dtype):
    words = words_for(k, dtype)
    with np.errstate(all="ignore"):
        ref = words.view(np.float32).astype(dtype).view(np.uint8)
    mode = "nonsat" if k in FP8 else "sat"
    lean = []
    for i in range(0, len(words), 1024):
        lean.extend(send("round", k, 127, mode, "f32", *(f"{int(w):08x}" for w in words[i:i+1024])))
    got = np.array(lean, dtype=np.uint8)
    assert len(got) == len(ref)
    different = got != ref
    both_nan = np.zeros(len(words), dtype=bool)
    if k in FP8:
        both_nan = np.isnan(got.view(dtype)) & np.isnan(ref.view(dtype))
    mismatch = np.flatnonzero(different & ~both_nan)
    if mismatch.size:
        i = int(mismatch[0])
        raise AssertionError(f"{k} word {int(words[i]):08x}: lean={got[i]}, ml_dtypes={ref[i]}, "
                             f"{mismatch.size} mismatches")
    print(f"{k} {mode}: {len(words):,} agree, {different.sum():,} differ only in NaN bits.")
    return len(words)


def int8_cast(k, x, exponent):
    # Binary64 covers the complete exponent range of scaled binary32.
    # Clip *before* the byte cast so neither endpoint can wrap.
    with np.errstate(all="ignore"):
        q = np.rint(np.ldexp(x.astype(np.float64), 6 - exponent))
        return np.clip(np.where(np.isnan(q), 0, q), INT8[k], 127).astype(np.int8)


def compare_int8(send, k):
    words = np.arange(65536, dtype=np.uint32) << 16
    # The adjacent binary32 values around every signed transition, including saturation.
    mid = (np.arange(-129, 128, dtype=np.float32) + np.float32(0.5)) / np.float32(64)
    probes = np.concatenate((np.nextafter(mid, np.float32(-np.inf)), mid,
                             np.nextafter(mid, np.float32(np.inf))))
    words = np.unique(np.concatenate((words, probes.view(np.uint32))))
    ref = int8_cast(k, words.view(np.float32), 0).view(np.uint8)
    lean = []
    for i in range(0, len(words), 1024):
        lean.extend(send("round", k, 127, "sat", "f32", *(f"{int(w):08x}" for w in words[i:i+1024])))
    np.testing.assert_array_equal(np.array(lean, dtype=np.uint8), ref)
    print(f"{k} sat: {len(words):,} agree with NumPy rint, clip and int8 cast.")
    return len(words)


def source_blocks():
    rng = np.random.default_rng(52)
    for exponent in (-145, -128, -84, -30, -2, 0, 4, 15, 45, 64, 90, 118, 126):
        for _ in range(4):
            yield np.ldexp(rng.uniform(-1.95, 1.95, size=32), exponent).astype(np.float32)
    for _ in range(20):
        magnitudes = rng.integers(0, 0x7f800000, 32, dtype=np.uint32)
        signs = rng.integers(0, 2, 32, dtype=np.uint32) << 31
        yield (magnitudes | signs).view(np.float32)
    yield np.array([0., -0.] * 16, dtype=np.float32)
    yield np.array([-511/256, 5/512] + [0.]*30, dtype=np.float32)
    yield np.array([-255/128, -257/128, 255/128, 1/128] * 8, dtype=np.float32)
    for sign in (-1, 1):
        yield np.full(32, sign * np.finfo(np.float32).max, dtype=np.float32)
    yield np.array([57344, 61440, 464, 448, 1, 2, -0., np.finfo(np.float32).tiny] * 4,
                   dtype=np.float32)


def best_block(k, x):
    """Independent §6.3 scale selection. Clip FP8 before its NONSAT cast."""
    if k in INT8:
        max_exp = 0
    else:
        dtype = TYPES[k]
        largest = np.float32(ml.finfo(dtype).max)
        max_exp = int(np.frexp(largest)[1]) - 1
    peak = max(abs(x))

    def candidate(adj):
        raw = int(np.frexp(peak)[1]) - 1 - max_exp + adj
        exponent = max(-127, min(127, raw)) if peak else 0
        if k in INT8:
            q = int8_cast(k, x, exponent)
            shift = exponent - 6
        else:
            with np.errstate(all="ignore"):
                scaled = np.ldexp(x, -exponent)
                q = np.clip(scaled, -largest, largest).astype(dtype)
            shift = exponent
        values = [ticks(float(t)) for t in np.ldexp(q.astype(np.float64), shift)]
        loss = sum((ticks(float(t)) - v)**2 for t, v in zip(x, values))
        return loss, adj, exponent + 127, q.view(np.uint8).tolist(), values

    return min(candidate(0), candidate(1))


def compare_blocks(send):
    blocks = list(source_blocks())
    enc = {}
    for k, i in product(PROFILES, range(len(blocks))):
        x = blocks[i]
        out = send("encode32", k, *(f"{int(w):08x}" for w in x.view(np.uint32)))
        _, adj, scale, codes, values = best_block(k, x)
        assert (out["adjustment"], out["scale_byte"], out["codes"]) == (adj, scale, codes), (k, i)
        enc[k, i] = scale, out["packed"], values
    count = 0
    for a, b, i in product(PROFILES, PROFILES, range(len(blocks))):
        sx, bx, x = enc[a, i]
        sy, by, y = enc[b, (29*i + 11) % len(blocks)]
        out = send("packed-dot", a, b, sx, sy, *bx, *by)
        assert int(out["dot_ticks2"]) == sum(u*v for u, v in zip(x, y)), (a, b, i)
        count += 1
    print(f"Checked {len(enc)} binary32 blocks and {count:,} packed dots against NumPy and ml_dtypes reconstructions.")


if __name__ == "__main__":
    print(f"NumPy {np.__version__}, ml_dtypes {ml.__version__}")
    with batch() as command:
        total = sum(compare(command, k, dtype) for k, dtype in TYPES.items())
        total += sum(compare_int8(command, k) for k in INT8)
        print(f"Checked {total:,} conversions.")
        compare_blocks(command)
