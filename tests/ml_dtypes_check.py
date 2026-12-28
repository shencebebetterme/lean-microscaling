"""Optional external comparison against NumPy casts implemented by ml_dtypes.

Exercise all bfloat16 bit patterns promoted exactly to binary32, plus the
two binary32 neighbors of every relevant midpoint and the midpoint itself.
Only NaN payload/sign differences are canonicalized in the FP8 comparison.
"""
import ml_dtypes as ml
import numpy as np

from floating import BASE, FP8, batch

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


if __name__ == "__main__":
    print(f"NumPy {np.__version__}, ml_dtypes {ml.__version__}")
    with batch() as command:
        total = sum(compare(command, k, dtype) for k, dtype in TYPES.items())
    print(f"Checked {total:,} conversions.")
