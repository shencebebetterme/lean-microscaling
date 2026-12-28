# lean-microscaling

[English](README.md) · [OCP MX 1.1 规范](https://www.opencompute.org/documents/ocp-microxcaling-mx-specification-v1-1-0/) · [Lean 证明](Microscaling/) · [验证脚本](scripts/check.sh)

**让整块重构误差最小的尺度，也能让点积误差最小吗？** 取一个 MXFP4 块，首项为 7.5，其余 31 项都是 0.5。让它与第一个标准基向量做点积，精确结果为 7.5。

| 指数调整量 | 共享尺度 S | 重构结果 | 总平方误差 | 点积 | 点积绝对误差 |
|---:|---:|---|---:|---:|---:|
| 0 | 1 | 首项 6，其余 0.5 | **2.25** | 6 | 1.5 |
| 1 | 2 | 首项 8，其余 0 | 8 | 8 | **0.5** |

尺度 1 保住了全部小值，但把首项截到 6。尺度 2 让首项更接近原值，同时使 0.5 落在 0 与 1 的正中间，按平局取偶规则舍入到 0。点积只读取首项，因此选择尺度 2 更准确。

[Lean 通过实际的打包点积函数证明了这个例子](Microscaling/Examples.lean)。把 0.5 的个数改成 *n*，剩余位置补零，两种策略的总平方误差分别为 9/4 和 (1 + *n*)/4。Lean 检查了 *n* 从 0 到 31 的所有情况。仅当 *n* < 8 时，按最小总平方误差选择的策略会调高指数。误差相等时保留默认尺度。

## 本地运行

安装 [Elan](https://github.com/leanprover/elan)，使用仓库锁定的 Lean 4.35.0。Lean 库没有外部依赖，交叉检查只使用 Python 标准库。

```sh
lake build
.lake/build/bin/mx demo
.lake/build/bin/mx analyze 1 15 1 1 1
.lake/build/bin/mx table e2m1 127
.lake/build/bin/mx table int8 127 symmetric
./scripts/check.sh
```

- `analyze SHIFT N...` 读取 1 至 32 个整数，每个数除以 2^SHIFT，右侧补零。上面的例子表示 7.5 和三个 0.5。JSON 给出两种尺度、打包字节、重构值、误差界和总平方误差最小的调整量。
- `dot SHIFT X... Y...` 读取两组各 32 个整数，共用一个 SHIFT。每块单独选择尺度，返回原始点积、打包量化点积及其误差界。
- `table FORMAT BYTE [symmetric]` 输出给定 UE8M0 字节（0 到 255）下全部元素编码的 CSV 解码表。FORMAT 可取 `e5m2`、`e4m3`、`e3m2`、`e2m3`、`e2m1` 或 `int8`。只有 INT8 支持 `symmetric`，此时编码 128 标记为未使用。

一个 tick 等于 2⁻¹⁴⁹，足以精确表示任意有限的 Float32 值，也能表示一些 Float32 无法精确表示的数。SHIFT 取 0 到 149，输入幅值不得超过 Float32 最大有限值。JSON 中的 tick 计数用十进制字符串保存，点积和平方误差需乘以 2⁻²⁹⁸ 还原。非法参数返回退出码 2。

## 证明范围

| 模块 | 结果 |
|---|---|
| [Format](Microscaling/Format.lean) | 对照规范 §§5.1–5.4 实现六种元素解码器、32 元素块和 UE8M0。证明指数范围、有限值缩放和尺度字节 255 的整块 NaN 语义。 |
| [FP4](Microscaling/FP4.lean) | 证明 E2M1 查表值与字段解码一致。`rne` 将舍入结果与全部 16 种编码比较，证明最近值和不同幅值平局时取偶。`roundtrip` 证明数值回读后重新编码可恢复原码，负零归一化为正零。 |
| [Block](Microscaling/Block.lean) | 对照 §6.3 证明共享指数公式、范围和逐元素误差界。比较两个调整量的总平方误差。证明任一 NaN 或无穷输入使整块解码为 NaN。 |
| [Matrix](Microscaling/Matrix.lean) | 从 §§6.1–6.2 的点积推广到 (m × 32k) 与 (32k × n) 矩阵乘法的逐项误差界。左矩阵按行、右矩阵按列分块，各块可独立选择策略。 |
| [Packed](Microscaling/Packed.lean) | 自选布局把偶数位置存入低四位。`get_pack` 证明打包后读回原码。`kernel_correct` 证明以任意排列精确累加整数系数乘积、最后统一缩放，结果都等于重构向量的点积。 |
| [Examples](Microscaling/Examples.lean) | 除了尺度选择的反例，还证明逐次使用饱和 int8 加法时，改变累加顺序可分别得到 16 和 15.75。 |

设非零块的最大绝对值为 M，尺度指数取 floor(log₂ M) − 2 + 调整量，限制在 [−127, 127]。全零块取 S = 1。输入在 Float32 有限范围内时，调整量 0 给出 M < 8S，绝对误差至多 2S。调整量 1 给出 M < 4S，绝对误差至多 S/2。两处 S 分别指各策略所选的尺度。

若两个操作数的逐元素误差界为 eₓ、eᵧ，则对每个位置的 |x|eᵧ + |y|eₓ + eₓeᵧ 求和即可得到点积误差界。矩阵定理再对各块求和。这里假设乘积和累加精确，未计入最终转回 Float32 的舍入误差。

## 实现选择与验证边界

解码器保留负零和 FP8 特殊值。缩放结果超出 Float32 范围时，默认保留数学精确值，也可以传入其他处理函数。MXINT8 含隐式尺度 2⁻⁶。首版的量化编码器、误差证明和打包点积针对 MXFP4，其他格式目前覆盖解码。Lean 证明针对源码中的函数，尚未验证编译后的机器码或特定厂商硬件。

`./scripts/check.sh` 将构建警告视为错误，检查库声明所依赖的公理，使用 `leanchecker` 复核并执行 [Python 交叉检查](tests/reference.py)。独立实现用有理数遍历候选值，检查七种尺度字节下的全部编码、两种 INT8 策略、舍入中点及其相邻输入、极值、打包字节、点积和非法参数。
