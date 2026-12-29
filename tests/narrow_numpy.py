"""Compare all adjacent finite half boundaries against actual two-block NumPy dots."""
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import numpy as np
import ml_dtypes as ml

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from capture_narrow import encode, execute  # noqa: E402


def construct(indices, sign, side):
    """Realize the two terms of MX.Narrow.Construct, including mirror cases."""
    n = len(indices)
    e = np.maximum(indices // 1024 - 1, 0)
    m = 2 * np.where(indices < 1024, indices, 1024 + indices % 1024) + 1
    count, rem = np.divmod(m, 144)
    # Each integer 0..11 is a sum of two nonnegative E2M1 half-units.
    small = np.arange(12)
    first = np.searchsorted([0, 1, 2, 3, 4, 6, 8, 12], small, side="right")-1
    major = np.array([0, 1, 2, 3, 4, 6, 8, 12])[first]
    pieces = np.stack([major, small-major], axis=1) / 2
    a, b = (np.zeros((n, 2, 32), dtype=np.float32) for _ in range(2))
    a[:, 0, :28] = b[:, 0, :28] = 6 * (np.arange(28) < count[:, None])
    a[:, 0, 28:] = [6, 6, 0.5, 0.5]
    b[:, 0, 28:30] = pieces[rem // 12]
    b[:, 0, 30:] = pieces[rem % 12]
    a[:, 1, 0], b[:, 1, 0] = 1, side
    a[:, 0] *= sign
    if side:
        a[:, 1] *= sign
    scales = np.stack([e-23, e-51], axis=1)
    return encode(a, np.zeros_like(scales)), encode(b, scales)


def rows(indices, sign, side):
    left, right = construct(indices, sign, side)
    terms, acc, cast = execute(left, right, np.float32)
    wide_terms, wide_acc, ref = execute(left, right, np.float64)

    # Obtain the target midpoint from the actual half encodings. This check
    # is independent of the coefficient construction above.
    pair = np.stack([indices, indices+1], axis=1).astype(np.uint16).view(np.float16)
    mid = sign * pair.astype(np.float64).mean(axis=1)
    epsilon = (pair[:, 1].astype(np.float64) - pair[:, 0]) * 2.0**-27
    unsigned = indices | (0x8000 if sign < 0 else 0)
    expected_cast = unsigned + (indices % 2)
    expected_ref = expected_cast if side == 0 else unsigned + int(side > 0)
    expected_terms = np.stack([mid, side*sign*epsilon], axis=1)
    np.testing.assert_array_equal(terms, expected_terms)
    np.testing.assert_array_equal(wide_terms, expected_terms)
    np.testing.assert_array_equal(acc, mid)
    np.testing.assert_array_equal(wide_acc, mid + side*sign*epsilon)
    np.testing.assert_array_equal(cast.view(np.uint16), expected_cast)
    np.testing.assert_array_equal(ref.view(np.uint16), expected_ref)

    # Send all actual uncooked bytes to the compiled Lean verdict, including
    # both per-block words, the accumulator and both observed final words.
    result = np.empty((len(indices), 149), dtype=np.uint8)

    def little(w):
        return np.ascontiguousarray(w.astype(w.dtype.newbyteorder("<")))[:, None].view(np.uint8)

    for j, start in enumerate((0, 70)):
        for operand, pos in ((left, start), (right, start+33)):
            result[:, pos] = operand[1][:, j]
            result[:, pos+1:pos+33] = operand[0][:, j]
        result[:, start+66:start+70] = little(terms[:, j])
    result[:, 140:144] = little(acc)
    result[:, 144:146] = little(cast)
    result[:, 146:148] = little(ref)
    result[:, 148] = expected_cast != expected_ref
    return result


def main():
    print(f"NumPy {np.__version__}, ml_dtypes {ml.__version__}")
    subprocess.run(["lake", "--wfail", "build", "narrow-test"], cwd=ROOT, check=True)
    with TemporaryDirectory() as tmp:
        out = Path(tmp) / "observed"
        subprocess.run([sys.executable, ROOT / "scripts/capture_narrow.py", out], check=True)
        for sample in ("narrow-above", "narrow-tie", "narrow-below"):
            name = sample + ".json"
            if (out / name).read_bytes() != (ROOT / "examples" / name).read_bytes():
                raise AssertionError(f"recapture changed {name}")
        print("Three CPU captures reproduced byte for byte.")
        file = Path(tmp) / "observations.bin"
        with file.open("wb") as stream:
            for start in range(0, 0x7BFF, 1024):
                indices = np.arange(start, min(start+1024, 0x7BFF))
                for sign in (1, -1):
                    for side in (-1, 0, 1):
                        stream.write(rows(indices, sign, side).tobytes())
        answer = subprocess.check_output([ROOT / ".lake/build/bin/narrow-test", file], text=True)
    if answer.strip() != "190458 rows, 63486 double roundings":
        raise AssertionError(answer)
    print("Lean and NumPy agree on all 31,743 adjacent positive-magnitude boundaries, both signs "
          "and three residuals. 190,458 two-block dots, 63,486 double roundings.")


if __name__ == "__main__":
    main()
