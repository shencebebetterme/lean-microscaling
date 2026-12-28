# lean-microscaling

[中文说明](README.zh-CN.md) · [OCP MX 1.1](https://www.opencompute.org/documents/ocp-microxcaling-mx-specification-v1-1-0/) · [Lean proofs](Microscaling/FP/) · [Checks](scripts/check.sh)

Lean 4 proofs for **MXFP4, both MXFP6 formats and both MXFP8 formats**, from a binary32 input word to a packed block and mixed-format matrix multiplication. All five formats use one UE8M0 scale per 32 elements. The Lean package has no external dependencies.

## Can a 64-bit dot product change sign?

Yes, for the fixed-point kernel in this repository. It represents each element as a signed integer multiple of that format’s smallest subnormal. Give it two E5M2 blocks filled with **57,344**. The quantizer represents every input exactly with scale 1. Only the accumulator width changes.

| Calculation | Dot after rescaling |
|---|---:|
| Exact | 105,226,698,752 |
| Signed 70-bit multiply and add | 105,226,698,752 |
| Signed 64-bit multiply and add with wraparound | −2,147,483,648 |

[Lean verifies the sign flip](Microscaling/FP/Examples.lean) and [proves the minimum signed width](Microscaling/FP/Accumulator.lean) for **all 25 format pairs**, in every lane order. These widths apply to this integer representation and one 32-term reduction. Other implementations may use a different representation or precision.

### Try it

Install [Elan](https://github.com/leanprover/elan). The repository pins Lean 4.35.0.

```sh
lake build
.lake/build/bin/mx demo e5m2
.lake/build/bin/mx widths
.lake/build/bin/mx analyze e2m3 1 15 1 1 1
.lake/build/bin/mx encode32 e3m2 3f800000 80000000 00000001 80000001
.lake/build/bin/mx round e4m3 127 nonsat 0 464 465
.lake/build/bin/mx round e5m2 127 nonsat 0 61439 61440 -61440
```

The last two commands return `[126,127]» and `[123,124,252]». In E4M3 the tie at 464 rounds down to 448. In E5M2 the tie at 61,440 rounds up to the next binade and overflows. [The scalar proof](Microscaling/FP/Overflow.lean) relates both tests to nearest-even rounding with unbounded upper exponent, before applying SAT or NONSAT.

## What is proved

For nonzero peak magnitude M and adjustment a ∈ {0, 1}, the scale exponent is floor(log₂ M) − maxExp + a, clamped to [−127, 127]. The all-zero block uses S = 1. For finite inputs in binary32 range, the following **per-element absolute error bounds** use the S chosen in each column. Adjustment 1 prevents clipping.

| Format | CLI | maxExp | Largest magnitude | a = 0 | a = 1 | Payload bytes | Same-format MAC bits |
|---|---|---:|---:|---:|---:|---:|---:|
| MXFP4 E2M1 | `e2m1» | 2 | 6 | < 2S | ≤ S/2 | 16 | 14 |
| MXFP6 E2M3 | `e2m3» | 2 | 7.5 | < S/2 | ≤ S/8 | 24 | 18 |
| MXFP6 E3M2 | `e3m2» | 4 | 28 | < 4S | ≤ S | 24 | 24 |
| MXFP8 E4M3 | `e4m3» | 8 | 448 | < 64S | ≤ 8S | 32 | 42 |
| MXFP8 E5M2 | `e5m2» | 15 | 57,344 | < 8,192S | ≤ 2,048S | 32 | 70 |

**How much error is possible at a specific peak?** Let q be the nearest-even magnitude index for M and w(q) its scaled value. The maximum over the symmetric integer tick interval is the larger of |M − w(q)| and half the gap immediately before q, taken as zero at q = 0. [`worst_le_iff»](Microscaling/FP/Sharp.lean) proves this is the least uniform bound. [`budget_attained»](Microscaling/FP/Block.lean) constructs a block with the prescribed peak attaining it. The CLI uses this tighter bound for explicit format names.

| Source | Main results |
|---|---|
| [Fields](Microscaling/Format.lean) · [finite codes](Microscaling/FP/Format.lean) | `element_code» agrees with the separate field decoder. `reserved_iff» excludes all and only FP8 infinities and NaNs from finite arithmetic. |
| [Search](Microscaling/FP/Search.lean) · [rounding](Microscaling/FP/Rounding.lean) | Binary search, uniqueness of nearest-even magnitude, signed `rne» against every finite competitor, `roundtrip» and `round_clamp». |
| [Local error](Microscaling/FP/Error.lean) · [blocks](Microscaling/FP/Block.lean) | Half the actual adjacent spacing, exact clipping error, scale range and sharp block bound. `best_optimal» minimizes total squared error over **all finite payloads at the two candidate scales**, favoring a = 0 on a tie. |
| [Binary32](Microscaling/FP/Binary32.lean) | Raw sign preservation including −0, finite range, special blocks and `serialized_dot_error» for accepted serialized inputs. |
| [Layout](Microscaling/FP/Layout.lean) · [kernel](Microscaling/FP/Packed.lean) | A dense local layout with the first lane in the low bits. Four FP6 codes fill three bytes. Both directions of the byte round trip hold for all bit patterns. The finite kernel validates every lane and applies the scales once. |
| [Matrix](Microscaling/FP/Matrix.lean) · [fixed width](Microscaling/FP/Accumulator.lean) | `exact_iff» proves necessary and sufficient MAC width. `packedMatmul_error» bounds each entry of (m × 32k) times (32k × n), with independent operand formats and per-block adjustments. |
| [FP4 compatibility](Microscaling/FP/Compatibility.lean) | The general encoder agrees with the original seven-threshold implementation on codes, reconstructed values, total squared error and adjustment choice for all inputs. |

The dot bound sums |x|eᵧ + |y|eₓ + eₓeᵧ over lanes, using the two sharp block budgets. The matrix bound adds these over blocks. Scales and final block sums are applied exactly. No final binary32 rounding, compiled-machine-code correctness or vendor hardware conformance is assumed or proved.

## Command reference

One tick is 2⁻¹⁴⁹. Dots and squared errors use 2⁻²⁹⁸. JSON tick counts are decimal strings. `SHIFT» means integer numerators divided by 2^SHIFT (0–149). The numeric block commands accept magnitudes through the largest finite binary32 value. Input words are eight hexadecimal digits, optionally prefixed by `0x». Bytes are decimal.

| Command after `mx» | Result |
|---|---|
| `analyze [FORMAT] SHIFT N...» | Compare both adjustments for 1–32 numbers, padded on the right with zeros. Return packed bytes, reconstructions, squared error, error bound and best adjustment. |
| `encode32 FORMAT WORD...» | Encode 1–32 binary32 bit patterns with zero padding and minimum squared error. Return the adjustment, scale byte, lane codes and packed bytes. |
| `round FORMAT BYTE MODE SHIFT N...» | Fixed-scale scalar conversion. `sat» for all formats, `nonsat» for FP8. Replace SHIFT with `f32» for raw words. In numeric mode FP8 also accepts `nan», `inf» and `-inf». |
| `dot [LEFT [RIGHT]] SHIFT X... Y...» | Exactly 32 inputs per operand, one common shift. A single format applies to both sides. Report exact dot, fixed-width packed dot and bound. |
| `packed-dot LEFT RIGHT SX SY BX... BY...» | Read each scale and its exact payload length from the format table. Reject scale 255 and nonfinite lanes. Report integer sum, MAC width and dot. |
| `table FORMAT BYTE [symmetric]» | CSV decode table for any scale byte. Also supports `int8» with implicit factor 2⁻⁶ and optional exclusion of code 128. MXINT8 has a decoder only. |
| `batch» | Read the five JSON commands above `table», one space-separated command per line. Invalid lines produce `null» and set exit 2. Standalone errors exit 2. |
| `demo», `demo e5m2», `widths» | Run the FP4 and FP8 examples, or print the complete width matrix. |

Omitting the format in `analyze» or `dot» preserves the original FP4 output including its scale-only bound. Numeric zero is canonicalized to +0. `f32» and `encode32» preserve the negative-zero bit.

**Special values.** For block conversion, one NaN or either infinity forces scale 255 and all lanes decode as NaN. `encode32» chooses zero payload bits there. Scalar FP8 conversion follows Table 3. Scalar FP4/6 word conversion clamps infinities and chooses +0 for NaN. The decoder keeps exact mathematical products outside binary32 range by default and exposes an overflow callback.

## A different scale can win the dot

For [the FP4 example](Microscaling/Examples.lean), put 7.5 in lane 0, then n copies of 0.5 and zeros. Compare with the first coordinate vector. Scale 1 gives dot 6 with squared reconstruction error 9/4. Scale 2 gives dot 8 with error (1 + n)/4. The selector doubles the scale exactly when n < 8. At n = 31 the lower reconstruction error gives the larger dot error. A second example shows how saturating after each int8 addition changes a dot from 16 to 15.75 when the lane order is reversed.

## Verification

```sh
./scripts/check.sh
```

The offline suite builds with warnings as errors, audits library axioms and replays modules with `leanchecker». Independent [field](tests/reference.py), [grid](tests/floating.py) and [binary32](tests/binary32.py) oracles use the Python standard library. The grid suite exercises **1,174,785 scalar probes** at all 255 finite scales, including every midpoint and a tick on either side, and checks 1,287 witnesses attaining the sharp error bound.

CI also runs the [optional NumPy comparison](tests/ml_dtypes_check.py) with [pinned versions](requirements-interop.txt). Use Python 3.13 in a virtual environment.

```sh
python -m pip install --only-binary=:all: -r requirements-interop.txt
python tests/ml_dtypes_check.py
```

Across 328,198 scalar conversions at scale 1, every non-NaN output matched `ml_dtypes» bit for bit. For 15,384 E4M3 and 127 E5M2 cases both outputs were NaNs with different bits. The comparison checks FP8 NaN class and reports those byte differences separately. It uses FP8 NONSAT and FP4/6 SAT, excluding FP4/6 NaN inputs whose scalar conversion is implementation-defined.

For a block-level check, the same script independently selects both candidate scales using NumPy, clips before casting to FP8, and compares the winning scale and every code on 370 binary32 blocks. It feeds the encoded bytes back into `packed-dot` and checks 1,850 results against exact dots of the independently reconstructed values.
