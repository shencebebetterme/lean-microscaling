# Lean Microscaling · 微缩放格式

从 OCP MX 的块共享尺度出发，逐步核对打包、点积和舍入。

[English](README.md) · [双重舍入](Microscaling/Narrow/README.zh-CN.md) · [命令速查](#命令速查) · [Hexagon 论文](https://hexagonmath.org/2612.12386v1) · [BibTeX](#引用) · [LeanFactory](https://github.com/shencebebetterme/LeanFactory/blob/main/README.zh-CN.md)

> **只改一个输入的符号位，最接近精确点积的 FP16 编码就从 `3c02` 变成了 `3c01`。NumPy 两次都返回 `3c02`。**

如果内核将 MXFP4 点积写成 FP16，可以用量化后操作数的精确点积来核对最终编码。[CPU 实测](scripts/capture_narrow.py)显示，即使 FP32 求和舍入正确，也可能丢失决定哪个 FP16 值更近的那一位。

## 两次舍入各自正确，最后的半精度结果还会错吗？

在仓库根目录离线复验这两组 96 通道点积。[检查器](scripts/narrow.py)只需 Lean 4.35.0 和 Python 3.10+ 标准库。

```sh
lake build Microscaling.Narrow.Dot
out=$(mktemp -d)
python3 -S scripts/narrow.py examples/narrow-above.json \
  --write "$out/Above.lean"
python3 -S scripts/narrow.py examples/narrow-above.json \
  --verify "$out/Above.lean"

# 反例，预期退出码 1
python3 -S scripts/narrow.py examples/narrow-below.json \
  --write "$out/Below.lean"
```

| CPU 记录 | 精确点积 | FP32 总和 | FP16 转换 `output` | 直接舍入 `direct` | 退出码 |
|---|---|---|---|---|---:|
| [略高于中点](examples/narrow-above.json) | 1 + 3·2⁻¹¹ + 2⁻²⁵ | `3f803000` | `3c02` | `3c02` | `0` |
| [略低于中点](examples/narrow-below.json) | 1 + 3·2⁻¹¹ − 2⁻²⁵ | `3f803000` | `3c02` | **`3c01`** | `1` |

两个 FP32 总和都恰好落在相邻 FP16 值的中点，转换时按平局取偶规则选中 `3c02`。对略低于中点的输入，最后一条命令报告 `double_rounding` 并写出 `Below.lean`。[Lean 证明](Microscaling/Narrow/Dot.lean)两步舍入各自正确，`3c01` 的误差却严格更小。

若要求结果等同于直接舍入，应把中点两侧的输入都保留为回归用例。两类结论均由 Lean 以 `--trust=0` 复验。退出码 `2` 表示输入、证书或复验错误。

[采集指南](Microscaling/Narrow/README.zh-CN.md)说明 1 至 16 块的输入范围、有限编码和带符号零。Lean 核对每块点积是否精确，还根据精确总和检验 FP64 对照运行得出的 FP16 编码。证明依赖采集准确，范围不含输入量化误差和任意浮点重排。

在每块点积精确的条件下，至少需要两个块才能产生这种偏差。[对每一对相邻的有限 FP16 幅值，正负两侧各用两个块就足够](Microscaling/Narrow/Sign.lean)。[NumPy 实测](tests/narrow_numpy.py)在 190,458 组特意靠近边界的双块输入中测得 63,486 次双重舍入偏差，逐条与 Lean 核对一致。

## 证明了哪些结论？

用 Lean 4 验证 **MXFP4、两种 MXFP6、两种 MXFP8 和两种 MXINT8 编码范围**。从 Float32 原始位模式出发，证明覆盖舍入、共享尺度、打包、定宽点积和混合格式矩阵乘法。每 32 个元素共享一个 UE8M0 尺度。Lean 库没有外部依赖。

[OCP MX 1.1 规范](https://www.opencompute.org/documents/ocp-microxcaling-mx-specification-v1-1-0/) · [MXINT8](Microscaling/INT8/) · [浮点格式](Microscaling/FP/) · [混合运算](Microscaling/Profile/) · [GGML 内核复算](Microscaling/GGML/README.zh-CN.md) · [验证脚本](scripts/check.sh) · [复验命令与证明](https://github.com/shencebebetterme/LeanFactory/blob/main/PROJECTS.md#lean-microscaling)

设块内最大绝对值为 M，指数调整量 a 取 0 或 1。非零块的尺度指数为 floor(log₂ M) − maxExp + a，限制在 [−127, 127]。全零块取 S = 1。下表给出输入在 Float32 有限范围内时的**逐元素绝对误差界**。两列的 S 分别指各自选择的尺度。五种浮点格式在 a = 1 时都能避免截断。MXINT8 的条件见表后说明。

| 格式 | 命令行名称 | maxExp | 最大有限幅值 | a = 0 | a = 1 | 元素载荷字节数 | 同格式乘加位宽 |
|---|---|---:|---:|---:|---:|---:|---:|
| MXFP4 E2M1 | `e2m1` | 2 | 6 | < 2S | ≤ S/2 | 16 | 14 |
| MXFP6 E2M3 | `e2m3` | 2 | 7.5 | < S/2 | ≤ S/8 | 24 | 18 |
| MXFP6 E3M2 | `e3m2` | 4 | 28 | < 4S | ≤ S | 24 | 24 |
| MXFP8 E4M3 | `e4m3` | 8 | 448 | < 64S | ≤ 8S | 32 | 42 |
| MXFP8 E5M2 | `e5m2` | 15 | 57,344 | < 8,192S | ≤ 2,048S | 32 | 70 |
| MXINT8 非对称 | `int8` | 0 | 2 | < S/64 | ≤ S/128\* | 32 | 21 |
| MXINT8 对称 | `int8-symmetric` | 0 | 127/64 | < S/64 | ≤ S/128\* | 32 | 20 |

\* 两种 MXINT8 都有一个整数位，这里统一取 maxExp = 0，与 [Microsoft 的 INT8 参数](https://github.com/microsoft/microxcaling/blob/main/mx/formats.py)一致。a = 1 的半步界要求 M < 2¹²⁷。达到该阈值后，上调会超出尺度范围，本实现将尺度钳位到字节 254。两种调整结果相同，误差仍严格小于 S/64。对有限 Float32 输入块，非对称范围的负数始终满足半步界。[尺度证明](Microscaling/INT8/Scale.lean)和[最大有限输入反例](Microscaling/INT8/Overflow.lean)给出边界。

**MXINT8 的精确最坏误差。** 将输入和步长 d 都用 2⁻¹⁴⁹ 为单位的整数刻度表示。取 n = max(0, −min xᵢ)、p = max(0, max xᵢ)，负端容量 C 为 128 或 127。对整数刻度区间 [−n, p]，最小统一上界是

$$
E = \max\{\min(\max(n,p),d/2),\ n-Cd,\ p-127d\}.
$$

[`worst_le_iff`](Microscaling/INT8/Sharp.lean) 验证整个区间，[`budget_attained`](Microscaling/INT8/Block.lean) 构造同时满足这对正负峰值、并达到上界的块。该界是区间内最坏情况，某个给定块的各项误差可能都更小。

**两个候选与全局最优。** `analyze`、`encode32` 和 `dot` 的 `best` 在 a = 0、1 的两个尺度和全部合法载荷中最小化 SSE，平局选 0。额外的 `optimize` 命令仅用于 MXINT8。它还比较默认尺度的前一个有限尺度，仅在严格改进时采用。对任意整数刻度输入，[`global_optimal`](Microscaling/INT8/Optimize.lean) 证明这至多三个候选能取得 **全部 255 个有限尺度和全部合法载荷**中的最小 SSE。更粗的网格无法比上调一级更好。对非零块，尺度比默认值低两级或更多时，仅最大元素带来的损失就超过其余位置可能节省的总量。[排除其他尺度的证明](Microscaling/INT8/ScaleSearch.lean)也覆盖尺度上下限。

例如 `mx optimize int8 7 -128 1` 将 −1 和 1/128 编成字节 `[128,1]`，尺度为 1/2，误差为零。对称范围在该尺度无法精确表示 −1，平局保留尺度 1。`optimize_roundtrip` 证明每个可表示块经优化后均能无损恢复数值，尺度和字节可以改变。

**浮点格式的精确最坏误差。** 令 q 为 M 按最近值、平局取偶规则舍入后的幅值索引，w(q) 为相应的缩放后数值。比较 |M − w(q)| 和 q 前一个间隔的一半，取较大者，q 为零时前一间隔按零计算。[`worst_le_iff`](Microscaling/FP/Sharp.lean) 证明这就是对称整数刻度区间上的最小统一上界。[`budget_attained`](Microscaling/FP/Block.lean) 进一步构造了峰值恰好为 M 且达到该界的块。命令行显式指定格式时采用这个更紧的界。

| 证明模块 | 关键结果 |
|---|---|
| [字段解码](Microscaling/Format.lean) · [有限编码](Microscaling/FP/Format.lean) | `element_code` 证明幅值表与独立的逐字段解码器一致。`reserved_iff` 验证 FP8 非有限编码的排除条件。 |
| [二分查找](Microscaling/FP/Search.lean) · [舍入](Microscaling/FP/Rounding.lean) | 证明最近偶数幅值解唯一。`rne` 比较全部带符号的有限候选编码，`roundtrip` 验证回读，`round_clamp` 验证舍入后饱和的语义。 |
| [局部误差](Microscaling/FP/Error.lean) · [块量化](Microscaling/FP/Block.lean) | 证明相邻区间内的半间距界、饱和误差精确值、共享指数范围和块误差界。`best_optimal` 对**两种候选尺度下全部有限编码组合**最小化总平方误差，平局时取 a = 0。 |
| [INT8 补码](Microscaling/INT8/Format.lean) · [有符号舍入](Microscaling/INT8/Rounding.lean) · [打包](Microscaling/INT8/Packed.lean) | 两种范围都证明了合法字节往返、最近值与平局取偶、两端饱和、打包回读和拒绝条件。 |
| [32 位移位](Microscaling/INT8/BitRound.lean) · [字段转换](Microscaling/INT8/Fields.lean) · [共享尺度](Microscaling/INT8/FieldBlock.lean) | `scalarBits_eq`、`encodeBits_eq` 证明直接取字段、移位和加偏置与精确整数语义一致。右移前的两次 32 位加法均不溢出。给定 a 后可直接按字段编码，选择 a 时使用精确 SSE。 |
| [Float32 原始位模式](Microscaling/FP/Binary32.lean) | 保留负零，验证有限值范围和特殊块语义。`serialized_dot_error` 将原始输入、序列化字节、校验、解包和定宽点积连成一个误差定理。 |
| [存储布局](Microscaling/FP/Layout.lean) · [点积内核](Microscaling/FP/Packed.lean) | 自选紧密布局，较早的元素放在低位，每四个 FP6 编码占三个字节。任意位模式都能双向回读。有限值内核逐项校验，在累加后统一缩放。 |
| [矩阵](Microscaling/Profile/Matrix.lean) · [定宽乘加](Microscaling/Profile/Accumulator.lean) · [序列化](Microscaling/Profile/Binary32.lean) | `exact_iff` 给出乘加位宽的充要条件。`packedMatmul_error` 给出 (m × 32k) 与 (32k × n) 矩阵乘积的逐项误差界，左右格式和分块策略可独立选择。`serialized_matmul_error` 从成功校验的原始字编码一路证明到矩阵输出。 |
| [FP4 兼容性](Microscaling/FP/Compatibility.lean) | 对任意输入，通用算法与旧版七个分界点算法得到相同的编码、重构值、总平方误差和调整量。 |

点积误差界对各位置的 |x|eᵧ + |y|eₓ + eₓeᵧ 求和，其中 eₓ、eᵧ 是两块各自的逐元素误差界。矩阵定理再对各块求和。点积和矩阵界是保守上界。这些 MX 定理对尺度乘法和块间求和使用精确整数。单独的 GGML 模型还计入了 Float32 归约过程的舍入误差。证明覆盖 Lean 函数，尚未验证编译后的机器码或特定厂商硬件。

## MXFP4 推理内核在哪一步舍入？

[GGML 复算模型](Microscaling/GGML/README.zh-CN.md)直接读取 llama.cpp 通用 CPU 点积的 MXFP4 权重块和 Q8_0 激活块。有一组两块输入，分开执行乘法和加法得到 Float32 位模式 `4684fb36`，融合乘加得到 `4684fb37`。Lean 证明了这个差异，并为每个通过检查的块前缀给出舍入误差上界。[C 对照测试](tests/ggml_upstream.py)分别运行禁止自动融合的原版通用循环和显式调用 FMA 的改写版。

```sh
lake build
.lake/build/bin/mx demo ggml
.lake/build/bin/mx batch < examples/ggml.batch
```

### 最终字一致时也可能漏掉前缀错误

[六块 CPU 记录](examples/ggml-cpu.json)与[显式 FMA 记录](examples/ggml-fma.json)的
最终字都是 `4684dc70`，但第二块累加字相差一位。用分步乘加策略复算 FMA 记录时，
[检查在下标 1 失败](examples/ggml-bad-prefix.json)。证书既证明这一处不一致，
也给出只核对最终字会漏报的反例。

```sh
python3 scripts/ggml_trace.py examples/ggml-cpu.json
python3 scripts/ggml_trace.py examples/ggml-bad-prefix.json  # 预期退出码 1
python3 scripts/ggml_trace.py --emit-lean examples/ggml-cpu.json > /tmp/MX.lean
python3 scripts/ggml_trace.py --verify /tmp/MX.lean examples/ggml-cpu.json
```

执行 `lake build` 后，[文件检查器](scripts/ggml_trace.py)只依赖 Python 3.10+ 标准库。
检查与复验返回 0 表示通过，1 表示不匹配或溢出，2 表示输入、证书或复验错误。
两种结论的证书成功生成均返回 0。复验核对原始文件的 SHA-256 和全部重新生成的证明，
不会执行传入的源码。详见[格式、规模与证明范围](Microscaling/GGML/README.zh-CN.md#复验采集记录)。

## MXINT8 多一个负数编码，会改变什么？

[OCP MX 1.1 §5.3.4](https://www.opencompute.org/documents/ocp-microxcaling-mx-specification-v1-1-0/) 规定使用二进制补码，隐含 6 个小数位，允许为保持对称而停用最负编码。令整数系数为 z，重构值为 zS/64，步长 d = S/64。两种范围的零点均为 0。

| 命令行名称 | 系数范围 | 字节 `0x80` | 最小同范围累加位宽 |
|---|---|---|---:|
| `int8` | [−128, 127]，非对称 | −128，重构为 −2S | 21 |
| `int8-symmetric` | [−127, 127]，对称 | 解码为 `unused`，有限块校验拒绝 | 20 |

**舍入分界。** 固定 S 时，两个编码恰好在 x ≤ −127.5d 时不同。平局时非对称范围选偶数 −128，对称范围只能选 −127。两者误差相等，更负的输入才让非对称范围严格获益。[范围比较证明](Microscaling/INT8/Range.lean)和[整块平方误差证明](Microscaling/INT8/Optimal.lean)给出充要条件。

**尺度选择。** 对 `[−511/256, 5/512]` 右侧补 30 个零，测量整块平方误差和（SSE），单位取 (1/512)²。[Lean 验证的例子](Microscaling/INT8/Examples.lean)展示了同一输入如何选出不同尺度。

| 范围 | S = 1 时的系数与 SSE | S = 2 时的系数与 SSE | 选中的 S |
|---|---|---|---:|
| 非对称 | (−128, 1)，13 | (−64, 0)，29 | 1 |
| 对称 | (−127, 1)，45 | (−64, 0)，29 | 2 |

**累加器。** 32 个 −511/256 在非对称范围内都能量化为 −128。两个这样的块相乘，整数系数点积是 524,288。20 位有符号运算会回绕成 −524,288，21 位才够。只要两个 MXINT8 操作数中有一个采用对称范围，20 位就足够。[这个反例](Microscaling/Profile/Examples.lean)从真实 Float32 字 `0xbfff8000` 出发，对任意累加顺序成立。

## 64 位整数点积会算错符号吗？

本项目的定点内核把每个元素表示成该格式最小正非规格化数的整数倍。取两个 E5M2 块，每块都填入 32 个 **57,344**。选择尺度 1 就能精确表示全部输入。只改变乘加位宽，即可观察到符号翻转。

| 计算方法 | 恢复尺度后的点积 |
|---|---:|
| 数学精确值 | 105,226,698,752 |
| 有符号 70 位乘加 | 105,226,698,752 |
| 有符号 64 位乘加，溢出回绕 | −2,147,483,648 |

Lean [验证了这个反例](Microscaling/FP/Examples.lean)，也[证明了全部 49 种有序组合所需的最小有符号位宽](Microscaling/Profile/Accumulator.lean)，任意累加顺序都适用。位宽结论限定于这种整数表示和单个 32 项点积。采用其他数值表示或中间精度的硬件可能有不同要求。

### 本地运行

安装 [Elan](https://github.com/leanprover/elan)，使用仓库锁定的 Lean 4.35.0。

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

最后两条命令分别得到 `[126,127]` 和 `[123,124,252]`。E4M3 在 464 处恰好平局，向下舍入到 448。E5M2 在 61,440 处也恰好平局，却向上舍入并溢出。[标量转换证明](Microscaling/FP/Overflow.lean)说明，这两种判定都等价于先在指数上限不受约束的数值表上按目标精度舍入，再应用 SAT 或 NONSAT 规则。


## 命令速查

一个 tick 等于 2⁻¹⁴⁹。点积和平方误差的单位为 2⁻²⁹⁸。JSON 中的大整数以十进制字符串表示。`SHIFT` 表示把输入整数除以 2^SHIFT，取值 0 到 149。数值块命令允许的幅度上限为 Float32 最大有限值。Float32 原始字用八位十六进制表示，可加 `0x` 前缀。字节列表使用十进制。GGML 命令用十六进制字符串输入整块数据，数值单位为 2⁻¹⁵²。

| `mx` 后的命令 | 作用 |
|---|---|
| `analyze [FORMAT] SHIFT N...` | 对 1 至 32 个数右侧补零，比较两个调整量，返回打包字节、重构值、平方误差、误差界和最优调整量。 |
| `optimize FORMAT SHIFT N...` | 对两种 MXINT8 范围求全局最小 SSE。`exponent_delta` 是相对默认尺度的实际指数变化，取 −1、0 或 1。 |
| `encode32 FORMAT WORD...` | 编码 1 至 32 个 Float32 位模式，右侧补零，选择两个调整量中 SSE 较小者，返回调整量、尺度字节、元素编码和打包字节。 |
| `round FORMAT BYTE MODE SHIFT N...` | 固定尺度的标量转换。全部格式支持 `sat`，FP8 另支持 `nonsat`。用 `f32` 替代 SHIFT 即可输入原始字。FP8 和 INT8 数值模式还支持 `nan`、`inf` 和 `-inf`。 |
| `dot [LEFT [RIGHT]] SHIFT X... Y...` | 左右各 32 项，共用 SHIFT。只写一种格式时两边均采用该格式。输出精确点积、打包后的定宽点积及误差界。 |
| `packed-dot LEFT RIGHT SX SY BX... BY...` | 分别给出尺度和上表规定长度的字节序列。拒绝尺度 255、非有限元素和对称范围的字节 128。返回系数和、位宽和点积。 |
| `ggml-dot POLICY MXHEX Q8HEX ...` | 用 `split` 或 `fused` 对一组或多组 17 字节 MXFP4 和 34 字节 Q8_0 块求点积。返回 Float32 位模式、精确点积、误差及上界，或首个溢出位置。 |
| `ggml-check POLICY MXHEX Q8HEX WORD ...` | 逐块核对累加结果的位模式，报告首次不一致或溢出。 |
| `table FORMAT BYTE [symmetric]` | 按指定尺度字节生成 CSV 解码表。`table int8 BYTE symmetric` 与 `table int8-symmetric BYTE` 等价。 |
| `batch` | 逐行接收上述前八种 JSON 命令，参数用空格分隔。非法行输出 `null`，最后返回退出码 2。单条命令参数非法时也返回 2。 |
| `demo`、`demo e5m2`、`demo int8`、`demo ggml`、`widths` | 运行 FP4、FP8、INT8 或 GGML 例子，或输出完整的乘加位宽表。 |

省略 `analyze` 或 `dot` 的格式名时保留原 FP4 输出和仅依赖尺度的误差界。整数输入中的零统一为正零。`f32` 和 `encode32` 在浮点格式中保留负零，MXINT8 的两个输入零都编码为 0。`int8-full` 和 `int8-asymmetric` 是 `int8` 的别名。

**特殊值规则。** 块中有任意 NaN 或正负无穷时，尺度为 255，所有位置都解码为 NaN，`encode32` 此时选择全零载荷。FP8 标量转换遵循规范表 3。FP4、FP6 和 INT8 的标量原始字转换对无穷按符号饱和，对 NaN 选择零。缩放乘积超过 Float32 范围时，解码器默认保留数学精确值，也可传入其他溢出处理函数。MXINT8 仅有非对称范围的尺度字节 254 与系数 −128 组合会超出 Float32 有限范围，其精确值为 −2¹²⁸。

## 最小重构误差与点积精度

在 [FP4 例子](Microscaling/Examples.lean)中，首项取 7.5，随后放 n 个 0.5，剩余位置补零。与第一个标准基向量做点积，精确结果为 7.5。尺度 1 给出点积 6，整块总平方误差 9/4。尺度 2 给出点积 8，整块总平方误差 (1 + n)/4。仅当 n < 8 时，选择器会把尺度加倍。n = 31 时，总平方误差更小的策略反而使点积误差更大。另一个例子证明每次做饱和 int8 加法时，反转顺序可使点积从 16 变为 15.75。

## 验证

```sh
./scripts/check.sh
```

离线检查将构建警告视为错误，审查库声明的公理依赖，并通过 `leanchecker` 复核。独立的[字段](tests/reference.py)、[数值表](tests/floating.py)和 [Float32](tests/binary32.py) 检查只需 Python 标准库。数值表检查在 255 个有限尺度上运行 **1,174,785 个标量样例**，覆盖每个相邻中点及其两侧各一个 tick，并验证 1,287 个达到精确误差界的例子。[INT8 检查](tests/int8.py)另覆盖 526,320 个标量样例、2,052 个单侧误差界见证、1,670 个块，以及 602 个逐一穷举 255 种尺度的最优解对照。原始字段测试还包含 103,712 次 INT8 转换和 526 个指数边界块。

[GGML 离线检查](tests/ggml.py)用独立的整数算法核对 3,304 组点积及逐块轨迹。[证书测试](tests/ggml_replay.py)复验两种舍入策略、三个溢出阶段及中间前缀不匹配的案例，并拒绝过期或修改过的证书。[可选的上游测试](Microscaling/GGML/README.zh-CN.md)再用 C 实现核对相同输入。

手动触发的 GitHub Actions 工作流还使用[固定版本](requirements-interop.txt)运行[可选的 NumPy 对照](tests/ml_dtypes_check.py)。本地可以在 Python 3.13 虚拟环境中运行。

```sh
python -m pip install --only-binary=:all: -r requirements-interop.txt
python tests/ml_dtypes_check.py
```

尺度为 1 的 328,198 次浮点转换中，所有非 NaN 输出均与 `ml_dtypes` 逐位一致。E4M3 有 15,384 次、E5M2 有 127 次双方均为 NaN 但位模式不同。测试单列这些差异。对照采用 FP8 NONSAT 及 FP4/6 SAT，排除了规范允许由实现自行处理的 FP4/6 标量 NaN 输入。

两种 INT8 范围共 132,102 次标量转换与 NumPy 先 `rint`、再 `clip`、最后转 `int8` 的结果逐字节一致。块级对照独立计算两个候选尺度，在 FP8 类型转换前做饱和截断，核对 546 个 Float32 块的最优尺度和全部元素编码。脚本再把打包字节交给 `packed-dot`，用独立重构值的精确点积核对全部 49 种组合的 3,822 个结果。

## 引用

Ce Shen，[《Exact Scale Selection for MXINT8 with lean-microscaling》](https://hexagonmath.org/2612.12386v1)，Hexagon，2026 年。

[PDF](https://hexagonmath.org/pdf/2612.12386v1) · [下载 BibTeX](https://hexagonmath.org/api/bibtex/2612.12386v1)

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
