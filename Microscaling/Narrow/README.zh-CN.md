# MXFP4 点积的双重舍入

[English](README.md) · [项目首页](../../README.zh-CN.md) · [文件检查器](../../scripts/narrow.py) · [采集脚本](../../scripts/capture_narrow.py) · [LeanFactory](https://github.com/shencebebetterme/LeanFactory/blob/main/README.zh-CN.md)

Float32 点积再转成 Float16，结果是否等于**给定 MXFP4 操作数的精确点积直接按最近偶数舍入到 Float16**？
两步各自舍入正确时，最终结果仍可能相差一个编码。比较从量化后的操作数出发。

## 一个符号位怎样改变答案？

在[上侧](../../examples/narrow-above.json)和[下侧](../../examples/narrow-below.json)
两份 CPU 实测中，三个块点积按共享尺度还原后分别为 1、3·2⁻¹¹ 和 ±2⁻²⁵。
只有第三块左操作数第 0 个通道的符号位不同。
两次 Float32 总和均为 `3f803000`，恰好位于 `3c01` 和 `3c02` 的中点。
转为 Float16 时采用偶数端点 `3c02`。下侧样例的精确点积离 `3c01` 严格更近。

[另一份通过的记录](../../examples/narrow-tie.json)来自两个块相消的情况。
精确总和 −2⁻¹⁴ + 2⁻²⁵ 位于负数一侧次正规数与正规数的分界中点，
两条计算路径均得到 `8400`。

## 在仓库根目录复验

以下命令只需 Lean 4.35.0 和 Python 3.10 以上版本的标准库。写入时请指定新路径。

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

三种模式都重新生成 Lean 源码并运行 `lean --trust=0`。复验时先逐字节比较，
只有检查器重新生成的源码会交给 Lean。证书保留输入文件的 SHA-256 以及完整的类型化记录。
改变空白字符后需要重新签发，原文件可以逐字节复制到其他路径复验。

| 退出码 | 含义 |
|---|---|
| 0 | 记录满足约定。由 `checked` 推出语义定理 `NarrowReplay.result`。 |
| 1 | 已经内核验证的拒绝。`rejected` 给出具体原因，`incorrect` 否定语义保证。双重舍入另有 `counterexample` 和 `midpoint`。 |
| 2 | 输入格式错误、读写失败、证书不符或内核复验失败。 |

退出码 0 和 1 在检查、生成和复验三种模式下都返回相同的 JSON 字段。
`exact` 为精确点积，`residual` 为该点积减实测 Float32 总和。
两者用整数对表示，数值为 coefficient × 2^exponent。
`direct` 为直接按最近偶数舍入的半精度字，溢出时取 `null` 并给出排除全部有限候选的证明。

## 输入与诊断

字段须与[版本 1 的记录](../../examples/narrow-above.json)完全一致。
采用 UTF-8 JSON，最大 64 KiB，拒绝重复字段和额外字段。
有限浮点字使用无 `0x` 前缀的十六进制字符串，尺度和 `version` 使用 JSON 整数。
文件适配器支持 1 到 16 对块，Lean 库适用于任意有限列表。

| 字段 | 含义和对应的失败原因 |
|---|---|
| `blocks[].left`、`blocks[].right` | 左右操作数各有一个 E8M0 尺度字节 `scale`，取值 b 为 0–254，倍率为 2^(b−127)。`codes` 按通道顺序写 32 个十六进制数字，每个数字代表一个独立的 E2M1 编码。 |
| `blocks[].word` | 八位 Float32 块点积。`inexact_block` 指出首个与精确缩放结果不一致的块，编号从 0 开始。 |
| `accumulator` | 八位 Float32 总和。`wrong_accumulator` 表示该字与所有块的精确和按最近偶数舍入的结果不同。 |
| `output` | 四位 Float16 转换结果。`wrong_cast` 表示它与实测 Float32 总和的舍入结果不一致。 |
| `comparison` | 独立高精度路径最后得到的四位 Float16 字。`wrong_comparison` 表示它未通过精确总和的直接舍入检验。 |
| 最后检查 | `double_rounding` 表示前面的检查都通过，但 `output` 与精确总和的直接舍入结果不符。 |

精确零规范化为 +0，非零负数下溢成零时保留负号，转换已有的带符号零也保留符号。
检查器全程使用 2⁻²⁹⁸ 的整数倍，证明同时复核精确总和和带符号的残差。

## 内核证明

* [Grid.passes_iff](Round.lean) 将相邻中点的局部检查关联到**指数无上界**网格的最近偶数语义，
  覆盖次正规数和溢出中点。`Rounded.nearest` 比较所有带符号有限候选。
* [Record.sound 与 accepted_iff](Dot.lean) 将可执行结论关联到各阶段观测、直接舍入和最小绝对误差。
  在缩放及跨块求和精确的条件下，`Correct.ordered` 还覆盖任意块顺序和块内有符号 14 位整数乘加的任意通道顺序。
* [midpoint_exact 与 crossed](Midpoint.lean) 证明每个 Float16 中点都能用 Float32 精确表示。
  若两条路径不一致，第一次舍入必定从靠近奇数编码的一侧落到中点。
  [Stages.trap_iff](Dot.lean) 在各阶段检查通过的条件下也证明了逆命题。
  `double_error` 证明结果只差一个编码，而且绝对误差严格更大。
* [DoubleError.min_blocks](Dot.lean) 排除了单个精确块出错的可能。
  [every_boundary](Every.lean) 对 **31,743 对相邻的非负有限半精度字**逐一给出两个块构成的反例。
  中点的奇数有效数 m 最多占 12 位，分解 m = 144a + 12b + c 需要至多 28 个满幅通道和
  [另外四个乘积](Construct.lean)。第二块将总和朝奇数端点移动相邻间距的 2⁻²⁷。
  [every_signed_boundary](Sign.lean) 将构造推广到**正负两侧**，包括舍入到负零。
  精确总和非零时，将左操作数整体取负保持相同的偏差判据。

## 复采与差分核对

在仓库根目录使用 Python 3.13，向新环境安装[固定版本的依赖](../../requirements-interop.txt)。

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

生产脚本通过 `ml_dtypes` 0.5.3 完成 E2M1 和 E8M0 转换。
NumPy 2.1.3 在 CPU 上执行批量矩阵乘法、累加和半精度转换。
另一条路径使用 Float64 执行相同运算再转为半精度，整数检查器独立验证其最终字。

[可选的全中点测试](../../tests/narrow_numpy.py)把全部原始操作数、尺度和实测字交给
[编译后的 Lean 检查器](../../tests/NarrowBatch.lean)。每个分界都检查正负两种符号和中点及两侧的三个位置。
190,458 组点积与 Lean 逐条相符，其中 63,486 组出现双重舍入偏差。输入专门选在边界附近。
[离线测试](../../scripts/check.sh)还覆盖 Python 标准库的独立二进制转换、2,048 组固定种子的点积、
10,240 处单比特改动、非法输入、证书互换和三份样例的复验。

可信边界包括原始记录与执行过程的对应关系、Python 文件适配器和本地 Lean 工具链。
证明针对类型化记录，未覆盖未观测的中间步骤、任意浮点重排、部署内核、输入量化误差或一般的 Float64 精度。
失败样例说明了两次舍入的组合效应，NumPy 两步各自都正确。
