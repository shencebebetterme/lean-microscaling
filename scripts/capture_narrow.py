"""Capture CPU MXFP4 block dots and binary32 vs binary64 narrowing runs."""
import argparse
import json
from pathlib import Path

import ml_dtypes as ml
import numpy as np

FP4 = ml.float4_e2m1fn
E8M0 = ml.float8_e8m0fnu


def encode(values, exponents):
    """ml_dtypes conversion to one raw code byte per lane and scale."""
    values = np.asarray(values)
    powers = np.ldexp(1.0, exponents)
    lanes = values.astype(FP4)
    scales = powers.astype(E8M0)
    if not (np.array_equal(lanes.astype(np.float64), values)
            and np.array_equal(scales.astype(np.float64), powers)):
        raise ValueError("fixture must be representable before multiplication")
    return lanes.view(np.uint8), scales.view(np.uint8)


def execute(left, right, dtype):
    def decode(operand):
        lanes, scales = operand
        return lanes.view(FP4).astype(dtype) * scales.view(E8M0).astype(dtype)[..., None]

    x, y = decode(left), decode(right)
    # Batched matrix products keep the actual word of each 32-lane dot.
    terms = np.matmul(x[..., None, :], y[..., :, None])[..., 0, 0]
    total = np.sum(terms, axis=-1, dtype=dtype)
    return terms, total, total.astype(np.float16)


def capture(rows):
    a, b, sx, sy = zip(*rows)
    left, right = encode(a, sx), encode(b, sy)
    words, acc, cast = execute(left, right, np.float32)
    _, _, ref = execute(left, right, np.float64)

    def operand(side, index):
        lanes, scales = side
        return dict(scale=int(scales[index]), codes="".join(f"{c:x}" for c in lanes[index]))

    blocks = [dict(left=operand(left, i), right=operand(right, i), word=f"{w:08x}")
              for i, w in enumerate(words.view(np.uint32))]
    return dict(version=1, blocks=blocks, accumulator=f"{acc.view(np.uint32):08x}",
                output=f"{cast.view(np.uint16):04x}", comparison=f"{ref.view(np.uint16):04x}")


def captures():
    # The unscaled dots are 32, 48 and ±16. The final 30 lanes in the
    # last block cancel pairwise. Changing just one sign moves the dot
    # from one side of a half-precision midpoint to the other.
    a = [6, -4, 2, -1, 1.5, -1.5, 0.5, -0.5] * 4
    b = [1, 1, 3, -1, -1, -1, -1, 1] * 4
    c = [1, -0.5, 2, -1, -1, -1, -1, 1] * 4
    one = (a, b, -3, -2)
    fraction = (a, c, -7, -8)

    def residual(sign):
        x = [sign * 4, -0.0] + [0.5, -0.5, 1, -1, 1.5, -1.5] * 5
        y = [4, 6] + [2, 2, 0.5, 0.5, 3, 3] * 5
        return x, y, -14, -15

    # The second success ties at the negative normal/subnormal boundary.
    negative = ([-v for v in a], b, -10, -9)
    return {
        "narrow-above": capture([one, fraction, residual(1)]),
        "narrow-tie": capture([negative, residual(1)]),
        "narrow-below": capture([one, fraction, residual(-1)]),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    out = parser.parse_args().out
    if (np.__version__, ml.__version__) != ("2.1.3", "0.5.3"):
        parser.error("use the versions in requirements-interop.txt")
    out.mkdir(parents=True, exist_ok=True)
    if any(out.iterdir()):
        parser.error("expected an empty output directory")
    for name, record in captures().items():
        with (out / f"{name}.json").open("x", encoding="utf-8", newline="\n") as f:
            json.dump(record, f, sort_keys=True, indent=2)
            f.write("\n")


if __name__ == "__main__":
    main()
