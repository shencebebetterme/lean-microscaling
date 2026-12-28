# lean-microscaling

[中文说明](README.zh-CN.md) · [OCP MX 1.1](https://www.opencompute.org/documents/ocp-microxcaling-mx-specification-v1-1-0/) · [Lean proofs](Microscaling/) · [Run the checks](scripts/check.sh)

**Does the scale with smaller reconstruction error also give a better dot product?** Consider one MXFP4 block with a 7.5 followed by 31 copies of 0.5. Take its dot product with the first coordinate vector. The exact answer is 7.5.

| Adjustment | Scale S | Reconstructed block | Total squared error | Dot | Absolute dot error |
|---:|---:|---|---:|---:|---:|
| 0 | 1 | 6, then 31 × 0.5 | **2.25** | 6 | 1.5 |
| 1 | 2 | 8, then 31 × 0 | 8 | 8 | **0.5** |

The finer grid preserves the small values and clips the outlier. Doubling the scale brings the outlier closer, but every 0.5 ties between 0 and 1 and rounds to even. [Lean checks the result through the packed dot kernel](Microscaling/Examples.lean). With just *n* copies of 0.5 and zero padding, the squared errors are 9/4 and (1 + *n*)/4. The proof checks all 32 cases. The selector doubles the scale exactly when *n* < 8, breaking equal losses in favor of adjustment 0.

## Run it

Use [Elan](https://github.com/leanprover/elan) with the pinned Lean 4.35.0 toolchain. The Lean package has no external dependencies.

```sh
lake build
.lake/build/bin/mx demo
.lake/build/bin/mx analyze 1 15 1 1 1
.lake/build/bin/mx table e2m1 127
.lake/build/bin/mx table int8 127 symmetric
./scripts/check.sh
```

- `analyze SHIFT N...` reads 1–32 signed integers divided by 2^SHIFT and pads with zeros. The example above represents 7.5 and three 0.5s. JSON includes both scales, packed bytes, reconstructed values, error bounds and the adjustment minimizing squared error.
- `dot SHIFT X... Y...` takes exactly 32 entries per operand, with a common shift. It selects a scale independently for each block and reports the original dot, packed dot and proven error bound.
- `table FORMAT BYTE [symmetric]` prints CSV for every element code at one UE8M0 byte (0–255). Use `e5m2`, `e4m3`, `e3m2`, `e2m3`, `e2m1` or `int8`. Only INT8 accepts `symmetric`, which marks code 128 unused.

A tick is 2⁻¹⁴⁹. This grid includes every finite binary32 input, plus finer values at larger magnitudes. The CLI accepts shifts 0–149 and magnitudes up to the largest finite binary32 value. Tick counts and squared tick counts in JSON are decimal strings to preserve precision. Multiply dots and squared errors by 2⁻²⁹⁸. Invalid inputs exit with status 2.

## What Lean proves

| Source | Scope |
|---|---|
| [Format](Microscaling/Format.lean) | §§5.1–5.4. Six element decoders, 32 lanes, scale exponent range and finite scaling. Scale byte 255 forces every lane to NaN. |
| [FP4](Microscaling/FP4.lean) | §5.3.3. The E2M1 table agrees with the field decoder. `rne` compares each rounded result to **all 16 codes** and proves the even low bit on a tie between magnitudes. `roundtrip` recovers each code except that numeric zero canonicalizes −0 to +0. |
| [Block](Microscaling/Block.lean) | §6.3. Scale formula, range, pointwise error, minimum loss over two adjustments. One NaN or infinity forces a NaN scale regardless of the payload. |
| [Matrix](Microscaling/Matrix.lean) | §§6.1–6.2 and an application. Entrywise error for (m × 32k) times (32k × n), with independent per-block choices. Store the right operand by columns. |
| [Packed](Microscaling/Packed.lean) | Even lanes occupy the low nibble. `get_pack` proves the layout round trip. `kernel_correct` proves exact integer accumulation followed by a single rescaling agrees with the reconstructed dot for every permutation. |
| [Examples](Microscaling/Examples.lean) | The scale tradeoff above and a second witness. With saturation after every int8 addition, changing the order gives 16 versus 15.75. |

For nonzero peak magnitude M, the scale exponent is floor(log₂ M) − 2 + adjustment, clamped to [−127, 127]. Zero blocks use S = 1. For finite inputs within binary32 range, adjustment 0 gives M < 8S and absolute error bounded by 2S. Adjustment 1 gives M < 4S and error at most S/2. Each bound uses its own chosen S.

Given lane error bounds eₓ and eᵧ, the dot bound sums |x|eᵧ + |y|eₓ + eₓeᵧ over the lanes. The matrix theorem adds these bounds over blocks. These results assume exact products and sums, with no final conversion to binary32.

## Scope and checks

The choices of adjustment, packing and arithmetic are explicit. The decoder preserves signed zero, distinguishes FP8 infinities and NaNs, and has an overflow callback for products outside binary32 range. The default keeps the exact mathematical product. MXINT8 uses implicit scale 2⁻⁶. The FP4 encoder uses saturating nearest-even rounding. The other formats have decoders only. Hardware behavior and the compiled executable are outside the Lean proof.

`./scripts/check.sh` builds with warnings treated as errors, audits library axioms, replays the Lean modules with `leanchecker`, and runs the [Python standard-library oracle](tests/reference.py). It checks every element code at seven scale bytes, both INT8 policies, midpoint neighbors, extreme inputs, packed bytes, dot products and invalid arguments. The oracle searches the codebook with exact fractions independently of the Lean midpoint comparisons.
