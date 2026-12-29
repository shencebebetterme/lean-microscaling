# Double rounding of MXFP4 dots

[中文](README.zh-CN.md) · [Project](../../README.md) · [File checker](../../scripts/narrow.py) · [Capture](../../scripts/capture_narrow.py) · [LeanFactory](https://github.com/shencebebetterme/LeanFactory)

The question is whether a binary32 dot stored as binary16 gives the **nearest
even binary16 word to the exact dot of the supplied MXFP4 operands**. The
two stages can each round correctly while their composition misses by one
code. All comparisons below start with quantized values.

## One bit reverses the answer

In the [above](../../examples/narrow-above.json) and
[below](../../examples/narrow-below.json) CPU runs, the three scaled block
dots are 1, 3·2⁻¹¹ and ±2⁻²⁵. Only the sign bit of lane 0 of the third left
operand changes. Binary32 rounds both totals to `3f803000`. That word lies
halfway between `3c01` and `3c02`, so the cast picks the latter, the even
endpoint. On the lower input, `3c01` is strictly closer to the exact sum.

The [other success](../../examples/narrow-tie.json) is a cancellation in
two blocks. The exact sum −2⁻¹⁴ + 2⁻²⁵ ties between the last negative
subnormal magnitude and the first negative normal magnitude. Both runs
choose `8400`.

## Replay from the repository root

Lean 4.35.0 and Python 3.10+ with the standard library suffice for these
commands. Use new output paths.

```sh
lake --wfail build
out=$(mktemp -d)
python3 -S scripts/narrow.py examples/narrow-tie.json
python3 -S scripts/narrow.py examples/narrow-above.json --write "$out/Above.lean"
python3 -S scripts/narrow.py examples/narrow-above.json --verify "$out/Above.lean"
status=0
python3 -S scripts/narrow.py examples/narrow-below.json --write "$out/Below.lean" || status=$?
test "$status" -eq 1
status=0
python3 -S scripts/narrow.py examples/narrow-below.json --verify "$out/Below.lean" || status=$?
test "$status" -eq 1
```

All modes regenerate Lean source and run the kernel with `--trust=0`.
Verification compares every byte with the regenerated source **before**
running Lean and gives Lean only the regenerated copy. The proof carries
the input file's SHA-256 and its complete typed record. A change in
whitespace requires reissuing the proof. Relocating the same bytes works.

| Exit | Meaning |
|---|---|
| 0 | The checked observation satisfies the contract. `NarrowReplay.result` derives the semantic guarantee from `checked`. |
| 1 | A checked refusal. `rejected` identifies the verdict and `incorrect` refutes the guarantee. A double rounding also yields `counterexample` and `midpoint`. |
| 2 | Malformed input, I/O error, certificate mismatch or failed kernel check. |

Exits 0 and 1 print the same JSON fields for check, issue and verification.
`exact` is the dot and `residual` is the dot minus the observed accumulator.
A pair of integers represents coefficient × 2^exponent. `direct` is the
nearest-even half word, or `null` for overflow. An out-of-range result
produces a proof excluding every finite candidate.

## Input and diagnostics

Use exactly the fields of [this version 1 file](../../examples/narrow-above.json).
The checker accepts UTF-8 JSON up to 64 KiB, rejects duplicate or extra
fields, and expects finite words as hexadecimal strings without `0x`.
Scales and `version` are JSON integers. The file adapter supports 1–16
blocks. The library covers arbitrary finite lists.

| Field | Interpretation and first possible failure |
|---|---|
| `blocks[].left`, `blocks[].right` | Each side has an E8M0 `scale` byte b in 0–254 and `codes`, 32 hex digits in lane order, one unpacked E2M1 code each. The multiplier is 2^(b−127). |
| `blocks[].word` | Eight hex digits for the binary32 block dot. `inexact_block` identifies the first term differing from its exact scaled value, with a zero-based index. |
| `accumulator` | Eight digits for the binary32 total. `wrong_accumulator` means this word fails nearest-even against the exact sum of all terms. |
| `output` | Four digits for the binary16 cast. `wrong_cast` tests this word against the observed binary32 total. |
| `comparison` | Four digits for the binary16 output of a separate, wider run. `wrong_comparison` tests it directly against the exact sum. |
| Final check | `double_rounding` means all previous checks passed and the cast fails nearest-even against that same exact sum. |

Exact zero uses +0. A negative nonzero quantity rounding to zero retains
its sign. Casting a signed zero preserves that sign. The checker uses
integer multiples of 2⁻²⁹⁸ throughout. Its proof rechecks both the exact
sum and the signed residual.

## What the kernel proves

* [Grid.passes_iff](Round.lean) relates a test of the two adjacent midpoints
  to nearest-even over the **unbounded** exponent grid. This handles
  subnormal transitions and the tie at overflow. `Rounded.nearest` compares
  to every signed finite word.
* [Record.sound and accepted_iff](Dot.lean) connect the executable verdict
  to the recorded stages, direct rounding and minimum absolute error.
  `Correct.ordered` also applies to any block permutation and any lane
  order inside a signed 14-bit integer MAC with exact scaling and block sums.
* [midpoint_exact and crossed](Midpoint.lean) show that binary32 can represent
  every binary16 midpoint. A mismatch requires the first rounding to land
  on a midpoint from the side whose nearest endpoint has odd magnitude
  code. [Stages.trap_iff](Dot.lean) proves the converse under the same stage
  checks. `double_error` proves a one-code difference and strictly larger
  absolute error.
* [DoubleError.min_blocks](Dot.lean) excludes a failure in one exact block.
  [every_boundary](Every.lean) constructs a two-block failure for **each of
  the 31,743 adjacent pairs of finite nonnegative half words**. A midpoint's
  odd significand m fits in twelve bits. Writing m = 144a + 12b + c uses at
  most 28 full lanes and [four further products](Construct.lean). The second
  block adds or subtracts 2⁻²⁷ of the gap toward the odd endpoint.
  [every_signed_boundary](Sign.lean) extends the construction to **both
  signs**, including rounding to negative zero. Negating a left operand
  preserves the error criterion for a nonzero exact total.

## Recapture and compare

From the project root with Python 3.13, install the [pinned packages](../../requirements-interop.txt)
in a fresh environment.

```sh
out=$(mktemp -d)
python3.13 -m venv "$out/env"
py="$out/env/bin/python"
"$py" -m pip install --only-binary=:all: -r requirements-interop.txt
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
"$py" scripts/capture_narrow.py "$out/observed"
for name in narrow-above narrow-tie narrow-below
do
  cmp "examples/$name.json" "$out/observed/$name.json"
done
"$py" tests/narrow_numpy.py
```

The producer converts E2M1 and E8M0 through `ml_dtypes` 0.5.3. NumPy 2.1.3
runs batched CPU matrix products, sums their outputs, then casts to half.
The comparison repeats the operations in binary64 before casting to half.
The exact integer check independently validates that final word.

The [optional sweep](../../tests/narrow_numpy.py) sends every raw operand,
scale and observed word to the [compiled Lean verdict](../../tests/NarrowBatch.lean).
It covers both signs at each finite adjacent boundary, exactly on the
midpoint and one perturbation to either side. Lean agreed on 190,458 dots
and identified 63,486 double roundings. Those counts describe deliberately
chosen inputs. The [offline suite](../../scripts/check.sh) also exercises
Python's independent binary packing, 2,048 seeded dots, 10,240 single-bit
edits, malformed inputs, crossed proofs and the three certificates.

The checker trusts the capture's association with the run, the Python file
adapter and the local Lean toolchain. The proofs concern the typed values.
They establish no property of unobserved reduction steps, arbitrary
floating-point reassociation, a deployed kernel, input quantization error
or the general accuracy of binary64. The failing case illustrates a
rounding schedule, with both individual NumPy stages behaving correctly.
