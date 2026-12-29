# Replaying a llama.cpp MXFP4 × Q8_0 dot

[中文说明](README.zh-CN.md) · [Package overview](../../README.md) · [Example inputs](../../examples/ggml.batch)

A single extra rounding can change the final binary32 word. In the [two-block example](Examples.lean), the first block contributes 1/1024. The second contributes 17005 × 1025/1024. Their exact sum is representable. A separately rounded product loses one unit in the last place after addition.

Run from the repository root after installing the pinned Lean toolchain.

```sh
lake build
.lake/build/bin/mx demo ggml
.lake/build/bin/mx batch < examples/ggml.batch
```

The five lines of the batch exercise these decisions.

| Line | Input | Result |
|---|---|---|
| 1 | Captured split trace | Accepted, final word `4684fb36` |
| 2 | Captured fused trace | Accepted, final word `4684fb37`, zero error |
| 3 | Fused words replayed under split arithmetic | Rejected at block index 1, expected `4684fb36` |
| 4 | Combined scale 2⁻¹⁵⁰ and integer sum 2 | Result zero, error exactly one binary32 subnormal |
| 5 | 2²⁴ + 1 − 2²⁴ | Result zero, exact dot 1 |

## Verify a captured run

The [CPU trace](../../examples/ggml-cpu.json) uses the generic loop with
contraction disabled. The [explicit FMA trace](../../examples/ggml-fma.json)
uses a modified copy. Each records every accumulator word in a six-block
run on diagnostic inputs. After the first two blocks we add and subtract
2²⁴, apply a dense block using both nibble halves, then add a tiny term.
The two final words agree.

| Trace | Word at index 1 | Final word | Check |
|---|---|---|---|
| CPU, split | `4684fb36` | `4684dc70` | Accept |
| Explicit FMA, fused | `4684fb37` | `4684dc70` | Accept |
| [FMA words labeled split](../../examples/ggml-bad-prefix.json) | `4684fb37` | `4684dc70` | Reject at index 1 |

Run from the root after `lake build`. The [file CLI](../../scripts/ggml_trace.py)
needs Python 3.10+ with its standard library.

```sh
python3 scripts/ggml_trace.py examples/ggml-cpu.json
python3 scripts/ggml_trace.py examples/ggml-bad-prefix.json  # expected exit 1
python3 scripts/ggml_trace.py --emit-lean examples/ggml-cpu.json > /tmp/MX.lean
python3 scripts/ggml_trace.py --verify /tmp/MX.lean examples/ggml-cpu.json
python3 scripts/ggml_trace.py --emit-lean examples/ggml-bad-prefix.json > /tmp/BadMX.lean
python3 scripts/ggml_trace.py --verify /tmp/BadMX.lean examples/ggml-bad-prefix.json  # exit 1
```

The last command prints the following diagnostic.

```json
{"expected":"4684fb36","final_matches":true,"index":1,"observed":"4684fb37","reason":"mismatch","valid":false,"verified":true}
```

* Check and verify exit 0 for acceptance, 1 for a mismatch or overflow,
  and 2 for malformed input, size, usage, I/O, certificate or replay errors.
  Verification adds `"verified":true` for either confirmed verdict.
  Emission exits 0 for either verdict. A mismatched certificate gives
  `certificate mismatch` on stderr. A verified rejection still exits 1.
* Supply a UTF-8 JSON object with exactly `version` (integer 1), `policy`
  (`split` or `fused`), `lanes` (integer 32 times the block count), and
  `blocks` in execution order. Each block has exactly `mx`, `q8` and `word`,
  hex strings of 34, 68 and 8 digits without prefixes. Duplicate fields,
  missing words, invalid scales and nonfinite deltas fail before replay.
  Files are limited to 256 KiB and 1–256 blocks. Certificate mode supports
  up to 16 blocks.
* The verifier reads one input snapshot and compares the full regenerated
  certificate byte for byte, including the SHA-256 of that snapshot.
  Even adding a newline invalidates an old certificate. The supplied file
  is never run. Only a fresh proof built from integer literals and fixed
  constructors is compiled, in a private temporary directory. The proof
  contains the input bytes and observed words, so handle it like the data.
* Python parses the JSON and passes hex strings to `mx ggml-check`. The
  proof generator independently converts the strings to natural numbers.
  Lean's kernel recomputes the verdict from those numbers via
  `decide +kernel`. On acceptance it also checks the reported final word,
  ideal sum, rounded sum, absolute error and bound. A mismatch includes
  the result of checking the final word in isolation. When that check
  passes, `GGMLReplay.counterexample` disproves the universal claim that a
  matching final word suffices.
* File reading, JSON parsing, SHA-256 and source generation are outside
  the proof. The kernel starts at the policy, lane count, two byte arrays
  and observed words. A matching certificate cannot identify the producer,
  authenticate the policy, or detect omissions reflected consistently in
  the supplied lane count and observations.

## Contract

The target is the [generic single-row CPU loop](https://github.com/ggml-org/llama.cpp/blob/4ce0974e706b419540b3b3e94d08210963761654/ggml/src/ggml-cpu/quants.c#L307-L336) at llama.cpp revision `4ce0974e706b419540b3b3e94d08210963761654`. Read one or more block pairs in execution order. Each spans 32 lanes.

| Operand | Hex string, no separators or prefix | Interpretation |
|---|---|---|
| `MXHEX` | 34 digits, 17 bytes | Scale byte e ∈ [0, 254], then 16 packed E2M1 bytes. Byte j gives lane j in the low nibble and j+16 in the high nibble. |
| `Q8HEX` | 68 digits, 34 bytes | Little-endian finite binary16 delta h, then 32 signed two’s-complement bytes q. Both signs, zeros and subnormals are valid. |
| `WORD` | 8 digits, optional `0x` | Observed running sum as a binary32 word, most significant digit first. Any bit pattern can be supplied for comparison. |

See the upstream [structs](https://github.com/ggml-org/llama.cpp/blob/4ce0974e706b419540b3b3e94d08210963761654/ggml/src/ggml-common.h#L239-L281), [FP4 table](https://github.com/ggml-org/llama.cpp/blob/4ce0974e706b419540b3b3e94d08210963761654/ggml/src/ggml-common.h#L1164-L1167) and [halved scale lookup](https://github.com/ggml-org/llama.cpp/blob/4ce0974e706b419540b3b3e94d08210963761654/ggml/src/ggml-impl.h#L532-L550). GGML keeps its two operand arrays separate. Lean joins one pair into a 51-byte replay record. The existing `packed-dot` command uses consecutive lane packing and MX scales for both operands. Q8_0 carries its own half-precision delta.

```text
mx ggml-dot   POLICY MXHEX Q8HEX      [MXHEX Q8HEX      ...]
mx ggml-check POLICY MXHEX Q8HEX WORD [MXHEX Q8HEX WORD ...]
```

For these two positional commands, a well-formed request exits 0. Inspect the JSON `valid` field to determine success. The first overflow reports `index` (zero-based) and `stage` (`scale`, `product` or `accumulation`). A trace mismatch reports `index`, `expected` and `observed`. A malformed request, scale 255 or nonfinite delta exits 2. In batch mode invalid requests produce `null` and processing continues with a final exit code of 2.

## Arithmetic and proof boundary

Let c be twice the E2M1 value, n = Σ cᵢqᵢ, and D = h · 2^(e−128). The ideal block contribution is nD. Let R round to nearest binary32 with ties to even and gradual underflow. Both policies compute d = R(D) and start the running sum a at +0.

| Policy | Next accumulator | Interpretation |
|---|---|---|
| `split` | R(a + R(nd)) | Product and addition rounded separately |
| `fused` | R(a + nd) | One multiply-add rounding after the scale conversion |

The smallest nonzero product of scales is 2⁻²⁴ · 2⁻¹²⁸. This makes 2⁻¹⁵² an exact integer unit throughout. JSON `ideal`, `rounded`, `abs_error` and `bound` are decimal integer strings in those units. Multiply by 2⁻¹⁵² to recover real values. `word` is the final binary32 encoding.

Each exact operation costs zero. For an inexact result the proof charges half the spacing of the two adjacent binary32 magnitudes bracketing its unrounded input. Each block adds |n| times the scale charge, the product charge under `split`, and the accumulation charge. This bound can be attained, as in the cancellation example.

| Lean module | Main results |
|---|---|
| [Block](Block.lean) | `parse_iff`, `parse_record`, `record_parse` characterize valid bytes in both directions. `table_correct`, `repacked_values`, `sum_dot` and `tick_dot` connect the two half-block reductions to the existing FP4 decoder and exact dot. Each 16-lane partial sum fits a signed 16-bit accumulator. The full sum reaches 49,152 and needs 17 signed bits. |
| [Float32](Float32.lean) | `rne` compares against every finite signed binary32 value. `fields` relates the representation to binary32 words. `overflow_iff` includes the midpoint between the maximum finite magnitude and 2¹²⁸. `error_le` proves the local charge bound. |
| [Cast](Cast.lean) | `scale_exact`, `delta_exact` and `sum_cast_exact` show that all three inputs to the floating-point loop are exactly representable. |
| [Reduce](Reduce.lean) | `result_bits` proves the bound for the reported word. `result_ticks` translates it into the package’s 2⁻²⁹⁸ dot units. `drift` bounds differences across policies and block permutations. `first_overflow` locates the failed step after a successful prefix. |
| [Audit](Audit.lean) | `check_iff` characterizes success by independent reduction of every nonempty prefix and the final result. `first_problem` identifies the first failing record. `observed_error` bounds each accepted observation. |
| [Replay](Replay.lean) | `Packet.decode_exact` recovers all 51 bytes and the original word. `Capture.accepted` proves the nonempty length, every finite prefix, per-prefix errors and final bound from acceptance alone. `Capture.rejected` proves a correct prefix and the exact failing stage or two distinct words at the reported index. |
| [Examples](Examples.lean) | Kernel-checked witnesses cover cancellation, FMA contraction, subnormal loss, 16-bit wraparound and a case where only fusion avoids overflow. |

These theorems concern already quantized operands and the Lean arithmetic model. They exclude input quantization error, nonfinite propagation, flush-to-zero, reordered SIMD reductions, GPU kernels, external parsers, compilers and machine-code correctness. The model canonicalizes exact zero to +0. A nonzero quantity rounded to zero retains its sign. The finite profile stops at the first operation whose rounded magnitude would overflow.

## Compare with llama.cpp

The default [offline suite](../../scripts/check.sh) includes [3,304 dot and trace comparisons](../../tests/ggml.py). Its Python oracle rounds through integer bit lengths and discarded bits, independently of the Lean binary search. It exercises every scale, every FP4 code at every lane, all signed activation bytes, all finite half exponent classes, overflow midpoint neighbors, altered traces and malformed inputs.

The [optional comparison](../../tests/ggml_upstream.py) needs a little-endian host, a C11 compiler with strict binary32 evaluation and `libm`. Choose either command.

```sh
python3 tests/ggml_upstream.py --download
python3 tests/ggml_upstream.py --checkout /path/to/llama.cpp
```

The script checks SHA-256 digests of three pinned files, uses the upstream structs, coefficient table, [binary16 conversion](https://github.com/ggml-org/llama.cpp/blob/4ce0974e706b419540b3b3e94d08210963761654/ggml/src/ggml-impl.h#L421-L463) and scale helper, and extracts the generic dot function unchanged. It compiles with `-ffp-contract=off -fno-fast-math`. A second copy replaces the final multiply-add expression with `fmaf`. The test harness instruments two additional copies to record the running
word at every block in one pass. It compares those words against fresh
calls on each prefix using the uninstrumented functions. It also reproduces
the three JSON examples byte for byte and verifies certificates against
the fresh captures. Pass `--export DIR` with an existing directory to
write the examples there in place of the byte comparison.

On this corpus 2,781 finite prefixes matched the original generic loop and 2,782 matched the explicit FMA variant. Another 31 runs stopped at a nonfinite prefix. A separate sweep passes all 63,488 finite binary16 words through the generic loop. It follows each magnitude with its negative so the running sum returns to zero before the next probe. These are differential tests of the pinned source and the test harness. They provide no guarantee for a particular llama.cpp build or its runtime kernel dispatch.
