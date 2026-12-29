# 复算 llama.cpp 的 MXFP4 × Q8_0 点积

[English](README.md) · [项目概览](../../README.zh-CN.md) · [批量输入样例](../../examples/ggml.batch)

多舍入一次就可能改变 Float32 的末位。[两块输入的例子](Examples.lean)中，第一块贡献 1/1024，第二块贡献 17005 × 1025/1024。精确和恰好能用 Float32 表示。如果先把第二块的乘积舍入，再与第一块相加，结果就会少一个末位单位。

安装项目指定的 Lean 版本后，在仓库根目录运行以下命令。

```sh
lake build
.lake/build/bin/mx demo ggml
.lake/build/bin/mx batch < examples/ggml.batch
```

批量输入文件包含五行。

| 行号 | 输入 | 结果 |
|---|---|---|
| 1 | 分开乘加的轨迹 | 通过，末块结果为 `4684fb36` |
| 2 | 融合乘加的轨迹 | 通过，末块结果为 `4684fb37`，误差为零 |
| 3 | 用分开乘加核对融合乘加的轨迹 | 在块下标 1 拒绝，预期为 `4684fb36` |
| 4 | 合并尺度为 2⁻¹⁵⁰，整数和为 2 | 结果为零，误差恰为 Float32 最小正非正规数 |
| 5 | 2²⁴ + 1 − 2²⁴ | 结果为零，精确点积为 1 |

## 复验采集记录

[CPU 记录](../../examples/ggml-cpu.json)来自关闭自动融合的通用循环。
[显式 FMA 记录](../../examples/ggml-fma.json)来自单独修改的版本。
两者各在一次六块运算中记录全部累加字。诊断输入的前两块产生一位差异，
随后加上并减去 2²⁴，再处理一个高低半字节都有数据的稠密块和一个微小项。
两种策略的最终字相同。

| 记录 | 下标 1 的字 | 最终字 | 判定 |
|---|---|---|---|
| CPU 分步乘加 | `4684fb36` | `4684dc70` | 通过 |
| 显式 FMA 融合乘加 | `4684fb37` | `4684dc70` | 通过 |
| [把 FMA 记录标为分步乘加](../../examples/ggml-bad-prefix.json) | `4684fb37` | `4684dc70` | 拒绝，首处差异在下标 1 |

在仓库根目录执行 `lake build` 后，[文件检查器](../../scripts/ggml_trace.py)
只需 Python 3.10+ 标准库。

```sh
python3 scripts/ggml_trace.py examples/ggml-cpu.json
python3 scripts/ggml_trace.py examples/ggml-bad-prefix.json  # 预期退出码 1
python3 scripts/ggml_trace.py --emit-lean examples/ggml-cpu.json > /tmp/MX.lean
python3 scripts/ggml_trace.py --verify /tmp/MX.lean examples/ggml-cpu.json
python3 scripts/ggml_trace.py --emit-lean examples/ggml-bad-prefix.json > /tmp/BadMX.lean
python3 scripts/ggml_trace.py --verify /tmp/BadMX.lean examples/ggml-bad-prefix.json  # 退出码 1
```

最后一条命令的诊断如下。

```json
{"expected":"4684fb36","final_matches":true,"index":1,"observed":"4684fb37","reason":"mismatch","valid":false,"verified":true}
```

* 检查和复验的退出码为 0 时通过，1 表示不匹配或溢出，2 表示输入、规模、用法、文件、
  证书或复验错误。复验确认任一结论后都会加入 `"verified":true`，确认拒绝仍然返回 1。
  生成任一结论的证书成功时均返回 0。证书错配时标准错误含 `certificate mismatch`。
* 文件必须是 UTF-8 JSON 对象，字段为 `version`（整数 1）、`policy`（`split` 或
  `fused`）、`lanes`（总块数乘以 32 的整数）及按执行顺序排列的 `blocks`。
  每块只有 `mx`、`q8`、`word` 三个字符串，分别为无前缀的 34、68、8 位十六进制数字。
  禁止重复字段、漏记观测字、无效尺度和非有限半精度尺度。文件上限 256 KiB，
  块数为 1 到 256，证书最多覆盖 16 块。
* 复验脚本读取一次原始快照，重新生成含该快照 SHA-256 的证书并逐字节比对。
  即使只在文件末尾多加一个换行，原证书也会失效。脚本不会执行传入的 Lean 文件，
  只在私有临时目录编译用整数和固定构造器新生成的证明。证书包含原始数据及观测字，
  请按与原数据相同的要求保管。
* Python 解析 JSON 后把十六进制字符串交给 `mx ggml-check`，生成证明时独立将
  十六进制字符串转成自然数。内核从这些数出发以 `decide +kernel` 复算判定。
  正例还核对最终字、精确和、舍入和、绝对误差及上界。不匹配时同时给出单独核对
  最终字的结果。若只检查最终字会通过，`GGMLReplay.counterexample` 就能反驳
  “最终字一致必然代表全部前缀一致”。
* 文件读写、JSON 解析、SHA-256 和证明生成位于内核证明之外。内核从运算策略、
  元素数、两个字节数组及观测字出发。证书无法确认数据来源或声明的策略，
  也无法发现同时修改元素数和全部观测记录后仍自洽的漏记。

## 输入与输出

模型对应 llama.cpp 提交 `4ce0974e706b419540b3b3e94d08210963761654` 的[通用单行 CPU 循环](https://github.com/ggml-org/llama.cpp/blob/4ce0974e706b419540b3b3e94d08210963761654/ggml/src/ggml-cpu/quants.c#L307-L336)。按执行顺序输入一对或多对数据块，每对覆盖 32 个位置。

| 参数 | 十六进制编码 | 解释 |
|---|---|---|
| `MXHEX` | 34 位，17 字节，无前缀或分隔符 | 第一个字节是尺度 e ∈ [0, 254]。其余 16 字节存 E2M1，第 j 个载荷字节的低四位给位置 j，高四位给位置 j+16。 |
| `Q8HEX` | 68 位，34 字节，无前缀或分隔符 | 前两字节是小端有限 binary16 尺度 h，随后为 32 个补码有符号字节 q。允许正负号、零和非正规数。 |
| `WORD` | 8 位，可加 `0x` 前缀 | 当前累加器的 Float32 原始位模式，高位在前。任意位模式均可拿来核对。 |

可查阅上游的[结构体](https://github.com/ggml-org/llama.cpp/blob/4ce0974e706b419540b3b3e94d08210963761654/ggml/src/ggml-common.h#L239-L281)、[FP4 数值表](https://github.com/ggml-org/llama.cpp/blob/4ce0974e706b419540b3b3e94d08210963761654/ggml/src/ggml-common.h#L1164-L1167)和[半尺度转换](https://github.com/ggml-org/llama.cpp/blob/4ce0974e706b419540b3b3e94d08210963761654/ggml/src/ggml-impl.h#L532-L550)。GGML 将两个操作数放在独立数组中。Lean 把一对操作数组合成一条 51 字节的复算记录。库中原有的 `packed-dot` 按连续元素顺序打包，两边都用 MX 尺度。Q8_0 单独使用半精度尺度。

```text
mx ggml-dot   POLICY MXHEX Q8HEX      [MXHEX Q8HEX      ...]
mx ggml-check POLICY MXHEX Q8HEX WORD [MXHEX Q8HEX WORD ...]
```

以上两条位置参数命令对合法请求返回 0。用 JSON 字段 `valid` 判断核对是否通过。发生溢出时，返回首个失败的块下标 `index`（从 0 开始）和阶段 `stage`（`scale`、`product` 或 `accumulation`）。观测值不一致时返回 `index`、`expected` 和 `observed`。命令格式不合法、尺度为 255 或半精度尺度非有限时，退出码为 2。批处理遇到非法行会输出 `null` 并继续，最后以 2 退出。

## 算法和证明边界

记 c 为 E2M1 解码值的两倍，n = Σ cᵢqᵢ，D = h · 2^(e−128)。每块的精确贡献是 nD。R 表示 Float32 最近舍入，平局取偶，允许逐渐下溢。两种策略都先算 d = R(D)，累加器 a 从 +0 开始。

| 策略 | 下一次累加值 | 舍入位置 |
|---|---|---|
| `split` | R(a + R(nd)) | 乘法和加法分别舍入 |
| `fused` | R(a + nd) | 合并尺度之后，乘加只舍入一次 |

两个尺度的最小非零乘积为 2⁻²⁴ · 2⁻¹²⁸，因此全程都能用 2⁻¹⁵² 为单位的整数精确表示。JSON 中的 `ideal`、`rounded`、`abs_error` 和 `bound` 都是以此为单位的十进制整数字符串，乘以 2⁻¹⁵² 即得到实际数值。`word` 是最终 Float32 编码。

如果某一步能精确表示，误差预算为零。其余步骤按舍入前绝对值所在区间的相邻 Float32 间距的一半计入预算。每块的预算由尺度舍入预算乘以 |n|、分开乘加时的乘法预算和加法预算组成。上面的消去例子恰好达到上界。

| Lean 模块 | 主要结论 |
|---|---|
| [Block](Block.lean) | `parse_iff`、`parse_record` 和 `record_parse` 刻画合法字节及双向往返。`table_correct`、`repacked_values`、`sum_dot` 和 `tick_dot` 把两个半块的求和与库中原有的 FP4 解码和精确点积关联起来。16 项的部分和能放进 16 位有符号整数。完整和可以达到 49,152，需要 17 位。 |
| [Float32](Float32.lean) | `rne` 将所选结果与任意有限有符号 Float32 值比较。`fields` 证明编码与数值一致。`overflow_iff` 包含最大有限值和 2¹²⁸ 的中点。`error_le` 给出局部误差界。 |
| [Cast](Cast.lean) | `scale_exact`、`delta_exact` 和 `sum_cast_exact` 证明进入浮点循环的三个量都能用 Float32 精确表示。 |
| [Reduce](Reduce.lean) | `result_bits` 为返回的位模式证明误差界。`result_ticks` 把它换算成库中点积的 2⁻²⁹⁸ 单位。`drift` 控制两个策略或两种块顺序之间的偏差。`first_overflow` 定位成功前缀之后的首个溢出。 |
| [Audit](Audit.lean) | `check_iff` 证明核对成功等价于分别复算每个非空前缀都匹配且最终结果正确。`first_problem` 定位第一条失败记录。`observed_error` 给出每个通过核对的观测值的误差界。 |
| [Replay](Replay.lean) | `Packet.decode_exact` 证明能还原原始 51 字节和逐块观测字。仅凭接受结论，`Capture.accepted` 就能推出非空长度、每个前缀的有限性与误差以及最终上界。`Capture.rejected` 证明此前缀均正确，并定位首处溢出阶段或两个不同的字。 |
| [Examples](Examples.lean) | Lean 内核检查了消去、融合乘加、非正规数丢失、16 位回绕和仅融合乘加能避免溢出的例子。 |

这些定理从已量化的操作数出发，覆盖 Lean 算术模型。范围之外的部分包括初始量化误差、非有限值传播、非正规数直接置零、重排后的 SIMD 归约、GPU 内核、外部解析器、编译器和机器码正确性。模型把精确零规范为 +0，非零量舍入到零时保留符号。首次舍入溢出时停止。

## 与 llama.cpp 对照

默认[离线回归](../../scripts/check.sh)包含 [3,304 组点积和逐块轨迹对照](../../tests/ggml.py)。Python 参考算法按整数位长及被丢弃的低位舍入，独立于 Lean 的二分搜索。它覆盖全部有限 MX 尺度，每个位置上的全部 FP4 编码，所有有符号激活字节，半精度所有有限指数，溢出中点及两侧，篡改轨迹和非法输入。

[可选上游对照](../../tests/ggml_upstream.py)需要小端主机、支持严格 Float32 求值的 C11 编译器和 `libm`。以下两条命令任选一条即可。

```sh
python3 tests/ggml_upstream.py --download
python3 tests/ggml_upstream.py --checkout /path/to/llama.cpp
```

脚本验证三个固定版本文件的 SHA-256 摘要，复用上游结构体、系数表、[binary16 转换](https://github.com/ggml-org/llama.cpp/blob/4ce0974e706b419540b3b3e94d08210963761654/ggml/src/ggml-impl.h#L421-L463)和半尺度转换，原样提取通用点积函数，并使用 `-ffp-contract=off -fno-fast-math` 编译。脚本另复制一份函数，将末尾乘加表达式改成显式调用 `fmaf`。测试又为这两个版本各生成一份带观测点的副本，一次运行就能记录每一块的累加字。
每个前缀再用不带观测点的函数从头运行，逐字对照。脚本还逐字节复现三份 JSON，
并直接对新采集的记录进行证书复验。指定 `--export DIR` 后将样例写入已有目录，
跳过与已有样例的字节比对。

本组样例中，原版通用循环有 2,781 个有限前缀逐位匹配，显式 FMA 改写版有 2,782 个有限前缀逐位匹配，另有 31 组在首个非有限前缀停止。独立的穷举测试还让全部 63,488 个有限 binary16 位模式通过通用循环。每个非负数之后输入对应的负数，保证下次测试前累加值回到零。这是针对固定源码和测试环境的差分测试，实际安装的 llama.cpp 构建方式和内核分派仍需单独确认。
