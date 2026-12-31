# Lean Microscaling

Trace OCP MX formats from a block’s shared scale through packing, dot products and rounding.

[中文说明](README.zh-CN.md) · [Double rounding](Microscaling/Narrow/README.md) · [Command reference](#command-reference) · [Hexagon paper](https://hexagonmath.org/2612.12386v1) · [BibTeX](#citation) · [LeanFactory](https://github.com/shencebebetterme/LeanFactory)

> **Flipping one input sign bit moved the nearest FP16 result from `3c02` to `3c01`. NumPy returned `3c02` both times.**

When testing a kernel that writes MXFP4 dot products to FP16, compare its output with the exact dot of the quantized operands. In these [CPU runs](scripts/capture_narrow.py), even a correctly rounded FP32 sum lost the bit that decided which FP16 value was closer.

## Can two correct roundings give the wrong half?

Replay both 96-lane examples from the repository root. The [offline checker](scripts/narrow.py) needs Lean 4.35.0 and Python 3.10+ (standard library only).

```sh
lake build Microscaling.Narrow.Dot
out=$(mktemp -d)
python3 -S scripts/narrow.py examples/narrow-above.json \
  --write "$out/Above.lean"
python3 -S scripts/narrow.py examples/narrow-above.json \
  --verify "$out/Above.lean"

# Counterexample, expected exit 1
python3 -S scripts/narrow.py examples/narrow-below.json \
  --write "$out/Below.lean"
```

| CPU recording | Exact dot | FP32 sum | FP16 `output` | FP16 `direct` | Exit |
|---|---|---|---|---|---:|
| [Above midpoint](examples/narrow-above.json) | 1 + 3·2⁻¹¹ + 2⁻²⁵ | `3f803000` | `3c02` | `3c02` | `0` |
| [Below midpoint](examples/narrow-below.json) | 1 + 3·2⁻¹¹ − 2⁻²⁵ | `3f803000` | `3c02` | **`3c01`** | `1` |

Both FP32 sums land exactly halfway between the two FP16 values. The cast breaks the tie toward the even word `3c02`. For the lower input, the last command reports `double_rounding` and writes `Below.lean`. [Lean proves](Microscaling/Narrow/Dot.lean) that both stages round correctly and that `3c01` has strictly smaller error.

If your output must match direct rounding, keep both inputs as regression tests. The checker runs Lean with `--trust=0` for both verdicts. Exit `2` indicates an input, certificate or verification error.

The [capture guide](Microscaling/Narrow/README.md) covers 1–16 blocks, finite words and signed zero. Lean checks each block dot for exactness and tests the FP16 word from a separate FP64 run against the exact total. The proof relies on accurate recording and excludes input quantization error and arbitrary reassociation.

If each block dot is exact, the error requires at least two blocks. [Two suffice for either sign at every midpoint between adjacent finite FP16 magnitudes](Microscaling/Narrow/Sign.lean). The [NumPy sweep](tests/narrow_numpy.py) found 63,486 double roundings in 190,458 two-block inputs deliberately chosen near boundaries. Lean agreed on every case.

## What is proved

Lean 4 proofs cover **MXFP4, both MXFP6 formats, both MXFP8 formats and both MXINT8 ranges**, from binary32 input words to packed blocks and mixed-format matrix multiplication. All seven profiles share one UE8M0 scale per 32 elements. The Lean package has no external dependencies.

[OCP MX 1.1](https://www.opencompute.org/documents/ocp-microxcaling-mx-specification-v1-1-0/) · [MXINT8](Microscaling/INT8/) · [Floating-point proofs](Microscaling/FP/) · [Mixed arithmetic](Microscaling/Profile/) · [GGML CPU replay](Microscaling/GGML/README.md) · [Checks](scripts/check.sh) · [Replay a proof](https://github.com/shencebebetterme/LeanFactory/blob/main/PROJECTS.md#lean-microscaling)

For nonzero peak magnitude M and adjustment a ∈ {0, 1}, the scale exponent is floor(log₂ M) − maxExp + a, clamped to [−127, 127]. The all-zero block uses S = 1. For finite inputs in binary32 range, the following **per-element absolute error bounds** use the S chosen in each column. Adjustment 1 prevents clipping for all five floating-point formats. The INT8 condition is given below.

| Format | CLI | maxExp | Largest magnitude | a = 0 | a = 1 | Payload bytes | Same-format MAC bits |
|---|---|---:|---:|---:|---:|---:|---:|
| MXFP4 E2M1 | `e2m1` | 2 | 6 | < 2S | ≤ S/2 | 16 | 14 |
| MXFP6 E2M3 | `e2m3` | 2 | 7.5 | < S/2 | ≤ S/8 | 24 | 18 |
| MXFP6 E3M2 | `e3m2` | 4 | 28 | < 4S | ≤ S | 24 | 24 |
| MXFP8 E4M3 | `e4m3` | 8 | 448 | < 64S | ≤ 8S | 32 | 42 |
| MXFP8 E5M2 | `e5m2` | 15 | 57,344 | < 8,192S | ≤ 2,048S | 32 | 70 |
| MXINT8 full | `int8` | 0 | 2 | < S/64 | ≤ S/128\* | 32 | 21 |
| MXINT8 symmetric | `int8-symmetric` | 0 | 127/64 | < S/64 | ≤ S/128\* | 32 | 20 |

\* Both INT8 profiles use one integer bit and maxExp = 0, consistent with [Microsoft’s INT8 parameters](https://github.com/microsoft/microxcaling/blob/main/mx/formats.py). The adjusted half-step guarantee requires M < 2¹²⁷. At or above that threshold the requested scale would overflow. We clamp it to byte 254. Both adjustments now coincide and the error remains strictly below S/64. For finite binary32 blocks, negative inputs in the full range always satisfy the half-step bound. See the [scale proof](Microscaling/INT8/Scale.lean) and [maximum finite input counterexamples](Microscaling/INT8/Overflow.lean).

**Sharp INT8 error.** Write the inputs and step d in units of 2⁻¹⁴⁹. Let n = max(0, −min xᵢ), p = max(0, max xᵢ) and C = 128 or 127 for the negative capacity. Over the integer tick interval [−n, p] the least uniform absolute error bound is

$$
E = \max\{\min(\max(n,p),d/2),\ n-Cd,\ p-127d\}.
$$

[`worst_le_iff`](Microscaling/INT8/Sharp.lean) covers the entire interval. [`budget_attained`](Microscaling/INT8/Block.lean) constructs a block with both prescribed peaks reaching this bound. An individual block can have smaller errors in every lane.

**Two choices and global optimality.** In `analyze`, `encode32` and `dot`, `best` minimizes SSE over both adjustments and all legal payloads, preferring a = 0 on a tie. The separate INT8 command `optimize` also considers the scale one exponent below the default and takes it only on strict improvement. [`global_optimal`](Microscaling/INT8/Optimize.lean) proves that checking at most three candidates suffices to find a minimum over **all 255 finite scales and every legal payload** for arbitrary integer ticks. A coarser grid cannot improve on adjustment 1. For a nonzero block, moving down two or more exponents costs more on the peak lane than the other lanes can save in total. [The proof](Microscaling/INT8/ScaleSearch.lean) includes both scale clamps.

For example, `mx optimize int8 7 -128 1` encodes −1 and 1/128 exactly as bytes `[128,1]` at S = 1/2. In the symmetric range −1 is out of range at this scale, and the tie rule retains S = 1. `optimize_roundtrip` proves numeric round-trip equality for every representable block, even if the scale and bytes change.

**Sharp floating-point error.** Let q be the nearest-even magnitude index for M and w(q) its scaled value. The maximum over the symmetric integer tick interval is the larger of |M − w(q)| and half the gap immediately before q, taken as zero at q = 0. [`worst_le_iff`](Microscaling/FP/Sharp.lean) proves this is the least uniform bound. [`budget_attained`](Microscaling/FP/Block.lean) constructs a block with the prescribed peak attaining it. The CLI uses this tighter bound for explicit format names.

| Source | Main results |
|---|---|
| [Fields](Microscaling/Format.lean) · [finite codes](Microscaling/FP/Format.lean) | `element_code` agrees with the separate field decoder. `reserved_iff` excludes all and only FP8 infinities and NaNs from finite arithmetic. |
| [Search](Microscaling/FP/Search.lean) · [rounding](Microscaling/FP/Rounding.lean) | Binary search, uniqueness of nearest-even magnitude, signed `rne` against every finite competitor, `roundtrip` and `round_clamp`. |
| [Local error](Microscaling/FP/Error.lean) · [blocks](Microscaling/FP/Block.lean) | Half the actual adjacent spacing, exact clipping error, scale range and sharp block bound. `best_optimal` minimizes total squared error over **all finite payloads at the two candidate scales**, favoring a = 0 on a tie. |
| [INT8 fields](Microscaling/INT8/Format.lean) · [rounding](Microscaling/INT8/Rounding.lean) · [packing](Microscaling/INT8/Packed.lean) | Byte round trips, signed nearest-even conversion, both saturation limits, packed round trips and exact validation conditions for both ranges. |
| [32-bit shift](Microscaling/INT8/BitRound.lean) · [word conversion](Microscaling/INT8/Fields.lean) · [shared scale](Microscaling/INT8/FieldBlock.lean) | `scalarBits_eq` and `encodeBits_eq` relate field extraction and biased shifts to exact integer semantics. Neither 32-bit addition before shifting can overflow. The field encoder takes an adjustment as input. Choosing the adjustment uses exact SSE. |
| [Binary32](Microscaling/FP/Binary32.lean) | Raw sign preservation including −0, finite range, special blocks and `serialized_dot_error` for accepted serialized inputs. |
| [Layout](Microscaling/FP/Layout.lean) · [kernel](Microscaling/FP/Packed.lean) | A dense local layout with the first lane in the low bits. Four FP6 codes fill three bytes. Both directions of the byte round trip hold for all bit patterns. The finite kernel validates every lane and applies the scales once. |
| [Matrix](Microscaling/Profile/Matrix.lean) · [fixed width](Microscaling/Profile/Accumulator.lean) · [serialization](Microscaling/Profile/Binary32.lean) | `exact_iff` proves necessary and sufficient MAC width. `packedMatmul_error` bounds each entry of (m × 32k) times (32k × n), with independent operand formats and per-block adjustments. `serialized_matmul_error` starts from accepted encodings of raw input words. |
| [FP4 compatibility](Microscaling/FP/Compatibility.lean) | The general encoder agrees with the original seven-threshold implementation on codes, reconstructed values, total squared error and adjustment choice for all inputs. |

The dot bound sums |x|eᵧ + |y|eₓ + eₓeᵧ over lanes, using the two sharp block budgets. The matrix bound adds these over blocks. These MX dot and matrix theorems apply scales and final block sums exactly. The separate GGML model includes binary32 rounding during reduction. The proofs cover Lean definitions and leave compiled code and hardware conformance open.

## Where does a real MXFP4 kernel round?

The [GGML replay model](Microscaling/GGML/README.md) takes the raw MXFP4 weights and Q8_0 activations used by llama.cpp’s generic CPU dot product. A two-block example ends in binary32 word `4684fb36` with separate multiplication and addition, or `4684fb37` with fused multiply-add. Lean proves the difference and bounds the rounding error at each accepted block boundary. The [C replay test](tests/ggml_upstream.py) checks the unmodified generic loop with contraction disabled and a separate explicit FMA variant.

```sh
lake build
.lake/build/bin/mx demo ggml
.lake/build/bin/mx batch < examples/ggml.batch
```

### A final-word check can miss a wrong prefix

The [six-block CPU trace](examples/ggml-cpu.json) and [explicit FMA
trace](examples/ggml-fma.json) both end at `4684dc70`. Their second
accumulators differ by one bit. Replaying the FMA words under the split
policy [fails at index 1](examples/ggml-bad-prefix.json). The certificate
proves this mismatch and gives a counterexample to checking only the final
word.

```sh
python3 scripts/ggml_trace.py examples/ggml-cpu.json
python3 scripts/ggml_trace.py examples/ggml-bad-prefix.json  # expected exit 1
python3 scripts/ggml_trace.py --emit-lean examples/ggml-cpu.json > /tmp/MX.lean
python3 scripts/ggml_trace.py --verify /tmp/MX.lean examples/ggml-cpu.json
```

After `lake build`, the [file CLI](scripts/ggml_trace.py) needs only Python
3.10+ and its standard library. Check and verify return 0 for acceptance,
1 for a mismatch or overflow, and 2 for input, certificate or replay errors.
Emission succeeds with exit 0 for either verdict. Verification checks the
original file's SHA-256 and the full regenerated proof. It never executes the
provided source. [Format, limits and proof boundary](Microscaling/GGML/README.md#verify-a-captured-run)
cover the exact serialized bytes, observed words and per-prefix bounds.

## What does one extra negative code change?

[OCP MX 1.1 §5.3.4](https://www.opencompute.org/documents/ocp-microxcaling-mx-specification-v1-1-0/) specifies two’s complement with six fractional bits and permits leaving the most negative code unused. With integer coefficient z and shared scale S, the reconstructed value is zS/64. Both ranges have zero point 0 and step d = S/64.

| CLI | Coefficients | Byte `0x80` | Minimum same-profile MAC bits |
|---|---|---|---:|
| `int8` | [−128, 127], asymmetric | −128, representing −2S | 21 |
| `int8-symmetric` | [−127, 127], symmetric | Decodes as `unused`, rejected by the finite parser | 20 |

**Rounding.** At fixed S the bytes differ exactly when x ≤ −127.5d. At equality, the full range picks the even coefficient −128 and the symmetric range saturates at −127. The absolute errors tie. Only inputs strictly below that midpoint benefit from the extra code. See the [scalar](Microscaling/INT8/Range.lean) and [block SSE](Microscaling/INT8/Optimal.lean) equivalences.

**Scale selection.** Take `[−511/256, 5/512]` followed by thirty zeros. Measure the sum of squared errors (SSE) in units of (1/512)². [Lean checks](Microscaling/INT8/Examples.lean) how the extra byte changes the selected scale.

| Range | Coefficients and SSE at S = 1 | Coefficients and SSE at S = 2 | Chosen S |
|---|---|---|---:|
| Full | (−128, 1), 13 | (−64, 0), 29 | 1 |
| Symmetric | (−127, 1), 45 | (−64, 0), 29 | 2 |

**Accumulator width.** Fill both blocks with the binary32 word `0xbfff8000` (−511/256). Under the full range, every coefficient becomes −128. The coefficient sum 524,288 wraps to −524,288 in signed 20-bit arithmetic. Using 21 bits recovers the exact sum. For an INT8 pair with at least one symmetric operand, 20 bits suffice. [The witness](Microscaling/Profile/Examples.lean) works in every lane order.

## Can a 64-bit dot product change sign?

Yes, for the fixed-point kernel in this repository. It represents each element as a signed integer multiple of that format’s smallest subnormal. Give it two E5M2 blocks filled with **57,344**. The quantizer represents every input exactly with scale 1. Only the accumulator width changes.

| Calculation | Dot after rescaling |
|---|---:|
| Exact | 105,226,698,752 |
| Signed 70-bit multiply and add | 105,226,698,752 |
| Signed 64-bit multiply and add with wraparound | −2,147,483,648 |

[Lean verifies the sign flip](Microscaling/FP/Examples.lean) and [proves the minimum signed width](Microscaling/Profile/Accumulator.lean) for **all 49 ordered profile pairs**, in every lane order. These widths apply to this integer representation and one 32-term reduction. Other implementations may use a different representation or precision.

### Try it

Install [Elan](https://github.com/leanprover/elan). The repository pins Lean 4.35.0.

```sh
lake build
.lake/build/bin/mx demo int8
.lake/build/bin/mx analyze int8 9 -1022 5
.lake/build/bin/mx encode32 int8-symmetric bfff8000 3c200000
.lake/build/bin/mx optimize int8 7 -128 1
.lake/build/bin/mx demo e5m2
.lake/build/bin/mx widths
.lake/build/bin/mx analyze e2m3 1 15 1 1 1
.lake/build/bin/mx encode32 e3m2 3f800000 80000000 00000001 80000001
.lake/build/bin/mx round e4m3 127 nonsat 0 464 465
.lake/build/bin/mx round e5m2 127 nonsat 0 61439 61440 -61440
```

The last two commands return `[126,127]` and `[123,124,252]`. In E4M3 the tie at 464 rounds down to 448. In E5M2 the tie at 61,440 rounds up to the next binade and overflows. [The scalar proof](Microscaling/FP/Overflow.lean) relates both tests to nearest-even rounding with unbounded upper exponent, before applying SAT or NONSAT.


## Command reference

One tick is 2⁻¹⁴⁹. Dots and squared errors use 2⁻²⁹⁸. JSON tick counts are decimal strings. `SHIFT` means integer numerators divided by 2^SHIFT (0–149). The numeric block commands accept magnitudes through the largest finite binary32 value. Input words are eight hexadecimal digits, optionally prefixed by `0x`. Byte lists are decimal. GGML commands use hexadecimal block strings and units of 2⁻¹⁵².

| Command after `mx` | Result |
|---|---|
| `analyze [FORMAT] SHIFT N...` | Compare both adjustments for 1–32 numbers, padded on the right with zeros. Return packed bytes, reconstructions, squared error, error bound and best adjustment. |
| `optimize FORMAT SHIFT N...` | Minimize SSE globally for either INT8 range. `exponent_delta` is the actual change from the default exponent, −1, 0 or 1. |
| `encode32 FORMAT WORD...` | Encode 1–32 binary32 bit patterns with zero padding and the lower SSE of the two adjustments. Return the adjustment, scale byte, lane codes and packed bytes. |
| `round FORMAT BYTE MODE SHIFT N...` | Fixed-scale scalar conversion. `sat` for all formats, `nonsat` for FP8. Replace SHIFT with `f32` for raw words. In numeric mode FP8 and INT8 also accept `nan`, `inf` and `-inf`. |
| `dot [LEFT [RIGHT]] SHIFT X... Y...` | Exactly 32 inputs per operand, one common shift. A single format applies to both sides. Report exact dot, fixed-width packed dot and bound. |
| `packed-dot LEFT RIGHT SX SY BX... BY...` | Read each scale and its exact payload length from the format table. Reject scale 255, nonfinite lanes and byte 128 in symmetric INT8. Report integer sum, MAC width and dot. |
| `ggml-dot POLICY MXHEX Q8HEX ...` | Reduce one or more pairs of 17-byte MXFP4 and 34-byte Q8_0 blocks with `split` or `fused` arithmetic. Return the binary32 word, exact dot, error and bound, or the first overflow. |
| `ggml-check POLICY MXHEX Q8HEX WORD ...` | Compare each accumulator word with the corresponding replayed prefix. Report the first mismatch or overflow. |
| `table FORMAT BYTE [symmetric]` | CSV decode table for any scale byte. `table int8 BYTE symmetric` is equivalent to `table int8-symmetric BYTE`. |
| `batch` | Read the eight JSON commands above `table`, one space-separated command per line. Invalid lines produce `null` and set exit 2. Standalone errors exit 2. |
| `demo`, `demo e5m2`, `demo int8`, `demo ggml`, `widths` | Run the FP4, FP8, INT8 and GGML examples, or print the complete width matrix. |

Omitting the format in `analyze` or `dot` preserves the original FP4 output including its scale-only bound. Numeric zero is canonicalized to +0. `f32` and `encode32` preserve the negative-zero bit for floating-point profiles. INT8 encodes both zeros as 0. `int8-full` and `int8-asymmetric` are aliases of `int8`.

**Special values.** For block conversion, one NaN or either infinity forces scale 255 and all lanes decode as NaN. `encode32` chooses zero payload bits there. Scalar FP8 conversion follows Table 3. Scalar FP4, FP6 and INT8 word conversions saturate infinities by sign and choose zero for NaN. The decoder keeps exact mathematical products outside binary32 range by default and exposes an overflow callback. Among MXINT8 blocks, only scale byte 254 with coefficient −128 can exceed the finite binary32 range. This yields exactly −2¹²⁸.

## A different scale can win the dot

For [the FP4 example](Microscaling/Examples.lean), put 7.5 in lane 0, then n copies of 0.5 and zeros. Compare with the first coordinate vector. Scale 1 gives dot 6 with squared reconstruction error 9/4. Scale 2 gives dot 8 with error (1 + n)/4. The selector doubles the scale exactly when n < 8. At n = 31 the lower reconstruction error gives the larger dot error. A second example shows how saturating after each int8 addition changes a dot from 16 to 15.75 when the lane order is reversed.

## Verification

```sh
./scripts/check.sh
```

The offline suite builds with warnings as errors, audits library axioms and replays modules with `leanchecker`. Independent [field](tests/reference.py), [grid](tests/floating.py) and [binary32](tests/binary32.py) oracles use the Python standard library. The floating-point suite exercises **1,174,785 scalar probes** at all 255 finite scales, including every midpoint and a tick on either side, and checks 1,287 witnesses attaining the sharp error bound. [INT8 checks](tests/int8.py) add 526,320 scalar probes, 2,052 attained one-sided bounds, 1,670 blocks and 602 comparisons against exhaustive search over 255 scales. The direct field tests add 103,712 INT8 conversions and 526 exponent-edge blocks.

The [offline GGML check](tests/ggml.py) compares 3,304 reductions and prefix traces against an independent integer oracle. The [certificate tests](tests/ggml_replay.py) replay both policies, all three overflow stages and the hidden prefix mismatch, and reject stale or modified proofs. The [optional upstream test](Microscaling/GGML/README.md#compare-with-llamacpp) checks the same cases against C.

The manual GitHub Actions workflow also runs the [optional NumPy comparison](tests/ml_dtypes_check.py) with [pinned versions](requirements-interop.txt). Use Python 3.13 in a virtual environment.

```sh
python -m pip install --only-binary=:all: -r requirements-interop.txt
python tests/ml_dtypes_check.py
```

Across 328,198 floating-point scalar conversions at scale 1, every non-NaN output matched `ml_dtypes` bit for bit. For 15,384 E4M3 and 127 E5M2 cases both outputs were NaNs with different bits. The comparison checks FP8 NaN class and reports those byte differences separately. It uses FP8 NONSAT and FP4/6 SAT, excluding FP4/6 NaN inputs whose scalar conversion is implementation-defined.

All 132,102 INT8 scalar conversions agree byte for byte with NumPy `rint`, `clip` and an `int8` cast. The block-level check independently selects both candidate scales using NumPy, clips before casting to FP8, and compares the winning scale and every code on 546 binary32 blocks. It feeds the encoded bytes back into `packed-dot` and checks 3,822 results across all 49 profile pairs against exact dots of the independently reconstructed values.

## Citation

Ce Shen. [Exact Scale Selection for MXINT8 with lean-microscaling](https://hexagonmath.org/2612.12386v1). Hexagon, 2026.

[PDF](https://hexagonmath.org/pdf/2612.12386v1) · [Download BibTeX](https://hexagonmath.org/api/bibtex/2612.12386v1)

```bibtex
@misc{hexagon:2612.12386v1,
  title={{Exact Scale Selection for MXINT8 with lean-microscaling}},
  author={{Ce Shen}},
  key={hexagon:2612.12386v1},
  howpublished={Hexagon preprint hexagon:2612.12386v1},
  year={2026},
  note={Contributor credit: Ce Shen. Text origin: Primarily AI-generated.
        All parts of this contribution have been checked and understood by a human.
        Declared AI tools: OpenAI generative AI tool (AI)},
  url={https://hexagonmath.org/2612.12386v1}
}
```
