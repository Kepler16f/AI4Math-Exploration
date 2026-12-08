# 已有结果与本项目的范围

发布前复查（2026-12-07）：对 OEIS 与相关条目、GitHub 提交和公开形式化平台做了定向检索，并检索了 arXiv、Zenodo、MathOverflow 等公开索引。以下链接给出最接近的公开先例。

| 先例 | 已覆盖内容 |
| --- | --- |
| [OEIS A081097](https://oeis.org/A081097) | 原问题、随位置变化的递推示例，以及 $m=5$ 的经验生成函数。 |
| [OEIS A046090](https://oeis.org/A046090) | $m=2$ 的相关 Pell 数列与经典递推。 |
| [blakestone-x/math，2026-11-27 提交](https://github.com/blakestone-x/math/commit/3a1ca46c6977b6134f340cf7f170a9c4dc1a9874) | 固定 $m=5$ 的全部正解、精确生成函数和 Lean 形式化；该生成函数也给出相应最小常系数阶。 |
| [Left to Solve #76426](https://github.com/lefttosolve2/open-math-agents/pull/76426) 与 [条目评议](https://lefttosolve.com/p/oeis-a081097) | 所形式化的是 $m=5$ 的分相位递推，不是全参数猜想。 |
| [Kalle Nikula-Gill 的手稿](https://github.com/KalleNikula-Gill/math-results/blob/f7025c7ea45d80cdbd0fb77fc5d0be8627f04424/results/79-stephan-nested-floor-recurrence/paper/paper.tex) | 已给出全参数的取整到负范数等价，并证明 $m=13$ 的最小仿射阶 14、最小齐次阶 15。 |
| [广义 Pell 方程的经典参考](https://www.numdam.org/item/JTNB_2002__14_1_257_0/) | 由模平方根分析广义 Pell 方程，不是本项目新方法。 |

本次检索未发现相同的**全参数例外集分类**（同时处理常系数及规定 $m$ 为周期）、**自由整数周期下周期与阶数同时至多 $m$**，或覆盖这些结论的端到端 Lean 形式化。可自由选周期的有理二阶最优性质一并包含在证明中。此判断只涉及查到的公开资料，不是全球优先权证明；不将取整化简、上述单参数结果或经典 Pell 方法认作本项目首先得到的结果。
