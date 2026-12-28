# lean-microscaling

[English](README.md) · [OCP MX 1.1 规范](https://www.opencompute.org/documents/ocp-microxcaling-mx-specification-v1-1-0/) · [Lean 证明](Microscaling/FP/) · [验证脚本](scripts/check.sh)

用 Lean 4 验证 **MXFP4、两种 MXFP6 和两种 MXFP8** 的量化过程，覆盖 Float32 原始位模式、块编码、打包点积和混合格式矩阵乘法。五种格式均由 32 个元素共享一个 UE8M0 尺度。Lean 库没有外部依赖。

## 64 位整数点积会算错符号吗？

本项目的定点内核把每个元素表示成该格式最小正非规格化数的整数倍。取两个 E5M2 块，每块都填入 32 个 **57,344**。选择尺度 1 就能精确表示全部输入。只改变乘加位宽，即可观察到符号翻转。

| 计算方法 | 恢复尺度后的点积 |
|---|---:|
| 数学精确值 | 105,226,698,752 |
| 有符号 70 位乘加 | 105,226,698,752 |
| 有符号 64 位乘加，溢出回绕 | −2,147,483,648 |

Lean [验证了这个反例](Microscaling/FP/Examples.lean)，也[证明了全部 25 种格式组合所需的最小有符号位宽](Microscaling/FP/Accumulator.lean)，任意累加顺序都适用。位宽结论限定于这种整数表示和单个 32 项点积。采用其他数值表示或中间精度的硬件可能有不同要求。

### 本地运行

安装 [Elan](https://github.com/leanprover/elan)，使用仓库锁定的 Lean 4.35.0。

```sh
lake build
.lake/build/bin/mx demo e5m2
.lake/build/bin/mx widths
.lake/build/bin/mx analyze e2m3 1 15 1 1 1
.lake/build/bin/mx encode32 e3m2 3f800000 80000000 00000001 80000001
.lake/build/bin/mx round e4m3 127 nonsat 0 464 465
.lake/build/bin/mx round e5m2 127 nonsat 0 61439 61440 -61440
```

最后两条命令分别得到 `[126,127]» 和 `[123,124,252]»。E4M3 在 464 处恰好平局，向下舍入到 448。E5M2 在 61,440 处也恰好平局，却向上舍入并溢出。[标量转换证明](Microscaling/FP/Overflow.lean)说明，这两种判定都等价于先在指数上限不受约束的数值表上按目标精度舍入，再应用 SAT 或 NONSAT 规则。

## 证明了哪些结论？

设块内最大绝对值为 M，指数调整量 a 取 0 或 1。非零块的尺度指数为 floor(log₂ M) − maxExp + a，限制在 [−127, 127]。全零块取 S = 1。下表给出输入在 Float32 有限范围内时的**逐元素绝对误差界**。两列的 S 分别指各自选择的尺度。调整量 1 可以避免饱和截断。

| 格式 | 命令行名称 | maxExp | 最大有限幅值 | a = 0 | a = 1 | 元素载荷字节数 | 同格式乘加位宽 |
|---|---|---:|---:|---:|---:|---:|---:|
| MXFP4 E2M1 | `e2m1» | 2 | 6 | < 2S | ≤ S/2 | 16 | 14 |
| MXFP6 E2M3 | `e2m3» | 2 | 7.5 | < S/2 | ≤ S/8 | 24 | 18 |
| MXFP6 E3M2 | `e3m2» | 4 | 28 | < 4S | ≤ S | 24 | 24 |
| MXFP8 E4M3 | `e4m3» | 8 | 448 | < 64S | ≤ 8S | 32 | 42 |
| MXFP8 E5M2 | `e5m2» | 15 | 57,344 | < 8,192S | ≤ 2,048S | 32 | 70 |

**已知峰值时，最坏误差到底有多大？** 令 q 为 M 按最近值、平局取偶规则舍入后的幅值索引，w(q) 为相应的缩放后数值。比较 |M − w(q)| 和 q 前一个间隔的一半，取较大者，q 为零时前一间隔按零计算。[`worst_le_iff»](Microscaling/FP/Sharp.lean) 证明这就是对称整数刻度区间上的最小统一上界。[`budget_attained»](Microscaling/FP/Block.lean) 进一步构造了峰值恰好为 M 且达到该界的块。命令行显式指定格式时采用这个更紧的界。

| 证明模块 | 关键结果 |
|---|---|
| [字段解码](Microscaling/Format.lean) · [有限编码](Microscaling/FP/Format.lean) | `element_code» 证明幅值表与独立的逐字段解码器一致。`reserved_iff» 证明整数运算仅排除 FP8 的无穷和 NaN 编码。 |
| [二分查找](Microscaling/FP/Search.lean) · [舍入](Microscaling/FP/Rounding.lean) | 证明最近偶数幅值解唯一。`rne» 比较全部带符号的有限候选编码，`roundtrip» 验证回读，`round_clamp» 验证舍入后饱和的语义。 |
| [局部误差](Microscaling/FP/Error.lean) · [块量化](Microscaling/FP/Block.lean) | 证明相邻区间内的半间距界、饱和误差精确值、共享指数范围和块误差界。`best_optimal» 对**两种候选尺度下全部有限编码组合**最小化总平方误差，平局时取 a = 0。 |
| [Float32 原始位模式](Microscaling/FP/Binary32.lean) | 保留负零，验证有限值范围和特殊块语义。`serialized_dot_error» 将原始输入、序列化字节、校验、解包和定宽点积连成一个误差定理。 |
| [存储布局](Microscaling/FP/Layout.lean) · [点积内核](Microscaling/FP/Packed.lean) | 自选紧密布局，较早的元素放在低位，每四个 FP6 编码占三个字节。任意位模式都能双向回读。有限值内核逐项校验，在累加后统一缩放。 |
| [矩阵](Microscaling/FP/Matrix.lean) · [定宽乘加](Microscaling/FP/Accumulator.lean) | `exact_iff» 给出乘加位宽的充要条件。`packedMatmul_error» 给出 (m × 32k) 与 (32k × n) 矩阵乘积的逐项误差界，左右格式和分块策略可独立选择。 |
| [FP4 兼容性](Microscaling/FP/Compatibility.lean) | 对任意输入，通用算法与旧版七个分界点算法得到相同的编码、重构值、总平方误差和调整量。 |

点积误差界对各位置的 |x|eᵧ + |y|eₓ + eₓeᵧ 求和，其中 eₓ、eᵧ 是两块各自的逐元素误差界。矩阵定理再对各块求和。点积和矩阵界是保守上界。最终尺度乘法及块间求和使用精确整数，未计入转回 Float32 的舍入误差。证明覆盖 Lean 函数，尚未验证编译后的机器码或特定厂商硬件。

## 命令速查

一个 tick 等于 2⁻¹⁴⁹。点积和平方误差的单位为 2⁻²⁹⁸。JSON 中的大整数以十进制字符串表示。`SHIFT» 表示把输入整数除以 2^SHIFT，取值 0 到 149。数值块命令允许的幅度上限为 Float32 最大有限值。Float32 原始字用八位十六进制表示，可加 `0x» 前缀。字节参数使用十进制。

| `mx» 后的命令 | 作用 |
|---|---|
| `analyze [FORMAT] SHIFT N...» | 对 1 至 32 个数右侧补零，比较两个调整量，返回打包字节、重构值、平方误差、误差界和最优调整量。 |
| `encode32 FORMAT WORD...» | 按最小平方误差编码 1 至 32 个 Float32 位模式，右侧补零，返回调整量、尺度字节、元素编码和打包字节。 |
| `round FORMAT BYTE MODE SHIFT N...» | 固定尺度的标量转换。全部浮点格式支持 `sat»，FP8 另支持 `nonsat»。用 `f32» 替代 SHIFT 即可输入原始字。FP8 数值模式还支持 `nan»、`inf» 和 `-inf»。 |
| `dot [LEFT [RIGHT]] SHIFT X... Y...» | 左右各 32 项，共用 SHIFT。只写一种格式时两边均采用该格式。输出精确点积、打包后的定宽点积及误差界。 |
| `packed-dot LEFT RIGHT SX SY BX... BY...» | 分别给出尺度和上表规定长度的字节序列。拒绝尺度 255 和非有限元素。返回系数和、位宽和点积。 |
| `table FORMAT BYTE [symmetric]» | 按指定尺度字节生成 CSV 解码表。另支持仅有解码器的 `int8»，其隐式尺度为 2⁻⁶，`symmetric» 可排除编码 128。 |
| `batch» | 逐行接收上述前五种 JSON 命令，参数用空格分隔。非法行输出 `null»，最后返回退出码 2。单条命令参数非法时也返回 2。 |
| `demo»、`demo e5m2»、`widths» | 运行 FP4 或 FP8 反例，或输出完整的乘加位宽表。 |

省略 `analyze» 或 `dot» 的格式名时保留原 FP4 输出和仅依赖尺度的误差界。整数输入中的零统一为正零。`f32» 和 `encode32» 保留负零符号位。

**特殊值规则。** 块中有任意 NaN 或正负无穷时，尺度为 255，所有位置都解码为 NaN，`encode32» 此时选择全零载荷。FP8 标量转换遵循规范表 3。FP4 和 FP6 的标量原始字转换对无穷使用饱和，对 NaN 选择正零。缩放乘积超过 Float32 范围时，解码器默认保留数学精确值，也可传入其他溢出处理函数。

## 最小重构误差与点积精度

在 [FP4 例子](Microscaling/Examples.lean)中，首项取 7.5，随后放 n 个 0.5，剩余位置补零。与第一个标准基向量做点积，精确结果为 7.5。尺度 1 给出点积 6，整块总平方误差 9/4。尺度 2 给出点积 8，整块总平方误差 (1 + n)/4。仅当 n < 8 时，选择器会把尺度加倍。n = 31 时，总平方误差更小的策略反而使点积误差更大。另一个例子证明每次做饱和 int8 加法时，反转顺序可使点积从 16 变为 15.75。

## 验证

```sh
./scripts/check.sh
```

离线检查将构建警告视为错误，审查库声明的公理依赖，并通过 `leanchecker» 复核。独立的[字段](tests/reference.py)、[数值表](tests/floating.py)和 [Float32](tests/binary32.py) 检查只需 Python 标准库。数值表检查在 255 个有限尺度上运行 **1,174,785 个标量样例**，覆盖每个相邻中点及其两侧各一个 tick，并验证 1,287 个达到精确误差界的例子。

CI 还使用[固定版本](requirements-interop.txt)运行[可选的 NumPy 对照](tests/ml_dtypes_check.py)。本地可以在 Python 3.13 虚拟环境中运行。

```sh
python -m pip install --only-binary=:all: -r requirements-interop.txt
python tests/ml_dtypes_check.py
```

尺度为 1 的 328,198 次转换中，所有非 NaN 输出均与 `ml_dtypes» 逐位一致。E4M3 有 15,384 次、E5M2 有 127 次双方均为 NaN 但位模式不同。测试单列这些差异。对照采用 FP8 NONSAT 及 FP4/6 SAT，排除了规范允许由实现自行处理的 FP4/6 标量 NaN 输入。

块级对照使用 NumPy 独立计算两种候选尺度，在 FP8 类型转换前做饱和截断，核对 370 个 Float32 块的最优尺度和全部元素编码。脚本再把打包字节交给 `packed-dot`，用独立重构值的精确点积核对 1,850 个结果。
