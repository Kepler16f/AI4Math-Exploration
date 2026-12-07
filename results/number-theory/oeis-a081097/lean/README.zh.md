# OEIS A081097：递推分类的 Lean 4 形式化

这里从 OEIS 原条目的双重取整方程出发，不把 Pell 方程或计算生成的数列当作题定义。序列只包含正整数解、按严格递增排序；Lean 中下标从 0 起。所有一般性定理均适用于整数非平方 $m\ge 2$，包括含平方因子的非平方数。

## 主定理

| 范围 | 已检查的 Lean 定理 |
|---|---|
| 原双重取整方程与两个负 Pell 范数的双向等价 | `A081097.floor_iff_pell` |
| 原方程全部正整数解形成的递增序列，从首次可用的位置满足整数常系数仿射递推 | `A081097.Sequence.floor_sequence_integer_stride` |
| 自由选周期时，有理仿射二阶可达；实系数下，即使只要求最终成立，也没有一阶周期仿射递推 | `A081097.Sequence.floor_periodic_rational_affine_two`、`A081097.Sequence.floor_sequence_no_periodic_lag_one` |
| 常系数有理递推，允许最终成立、阶数至多 $m$：仿射例外恰为 $\{5,13\}$，齐次恰为 $\{2,5,13\}$ | `A081097.affine_classification`、`A081097.homogeneous_classification` |
| 规定 $m$ 是系数的一个周期，允许实数系数且只要求最终成立：上述两个例外集合不变 | `A081097.prescribed_affine_classification`、`A081097.prescribed_homogeneous_classification` |
| 允许自选周期时，整数仿射的阶数与周期都可不超过 $m$ | `A081097.integer_period_lag_le_parameter` |
| 自选周期时，原序列在 m=5、13 的最小整数仿射阶分别为 4、7；尾部规则也不能更短 | `A081097.IntegerMin.literal_seq5_integer_minimum`、`A081097.IntegerMin.literal_seq13_integer_minimum` |
| $m=2,5,13$ 的实际取整数列：最小常系数仿射／齐次阶分别为 2/3、8/9、14/15（上界为整数构造，下界也排除仅最终成立的实常系数递推） | `A081097.SpecialSequences.literal_seq2_min_orders`、`literal_seq5_min_orders`、`literal_seq13_min_orders`（三条接口用有理数；实数下界在 `A081097.RealOrders`，经同一显式序列识别使用） |

“$m$ 是一个周期”不表示最小周期恰为 $m$。“阶数至多 $m$”允许末端系数为零或选更短的规则。仿射允许非零加法常数，齐次不允许。

## 证明与可复现性

- `Floor`、`Orbits`、`Windows`、`Sequence`：精确判定方程、最小保同余单位、唯一种子归约、正解的排序以及字面序列识别。
- `OrbitBoundBridge`、`Bounds`、`LargeRaw`、`GlobalBound`：实际种子数注入模平方根签名集合；将平方因子之和改写为可乘卷积来证明 $m\ge 54$ 的统一界，并由 Lean 内核检查有限剩余范围。
- `Certificates`、`SpecialSeeds`、`SpecialSequences`、`Orders`、`RealOrders`、`ExplicitOrders`：三个参数的双向种子分类、模 101 矩阵逆证书、最小阶证明、以及与原取整解列的认同。
- `Independence`、`Phases`、`FloorPeriods`、`SpecialRules`、`Main`、`Prescribed`：有理二阶、周期压缩、特殊参数整数规则和最终分类。

见 [REPRODUCE.md](REPRODUCE.md) 的构建命令、`build.log` 与 `axioms.log`。没有用 Python 测试代替 Lean 证明，没有使用 `sorry`、`native_decide` 或新增公理。一般参数的最简生成函数公式不是本包的主定理；此处通过轨道计数、线性代数及实指数的相位压缩来证明分类。

[OEIS A081097](https://oeis.org/A081097) 为原题。已知的单参数先例包括 [固定 $m=5$ 的 Lean 项目](https://github.com/blakestone-x/math/tree/3a1ca46c6977b6134f340cf7f170a9c4dc1a9874/A081097) 和 [$m=13$ 手稿](https://github.com/KalleNikula-Gill/math-results/blob/f7025c7ea45d80cdbd0fb77fc5d0be8627f04424/results/79-stephan-nested-floor-recurrence/paper/paper.tex)。本项目是对全参数证明的形式化，不主张这些个案或经典 Pell 方法的优先权。详见 [原创性复查](../PRIOR-WORK.md)。
