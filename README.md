# AI4Math-Exploration

这个仓库记录我们如何用 AI 辅助探索数学问题，并发布可独立核验的成果。每项成果按学科和问题编号归档，计划提供论文或研究笔记、可复现的验证脚本，以及对应的 Lean 4 形式化代码。每项成果会分别标明证明、计算复核和形式化的覆盖范围；尚未完成的验证不会写成已完成。

This repository documents AI-assisted mathematical exploration. Published entries will pair papers or research notes with reproducible verification scripts and corresponding Lean 4 formalizations, with the scope of each explicitly stated.

## 浏览与参与

- 本页即成果索引：按学科浏览，跨学科成果只保留一份正文。
- [归档模板](templates/result/README.md)：新成果从这里开始。
- [贡献与发布规范](CONTRIBUTING.md)：核验、复现与发布流程。
- [项目贡献者](CONTRIBUTORS.md)：项目署名与分工。

## 已发布成果与贡献

## 形式化覆盖

下表区分了 Lean 内核检查的内容与仍依赖外部计算或论证的部分；“完整”仅指该成果明确列出的结论范围。

| 成果 | 形式化程度 | Lean 已覆盖 | 尚未由 Lean 完整覆盖 |
|---|---|---|---|
| [OEIS A081097：全参数递推分类](number-theory/oeis-a081097/README.md) | 完整（所列定理） | 双重取整与 Pell 范数等价、全参数分类、递推存在性及特殊参数最小阶等；未使用 `sorry` 或新增公理。 | 一般参数的最简生成函数公式不属于本项形式化主张。 |
| [Friedman #17：六连方](combinatorics/friedman-17-hexominoes/README.md) | 部分形式化 | 35 个见证、结构完备性论证及至少 15 格下界；Lean 证明其中 5 个 15 格情形达到精确最小值。 | 其余 30 个精确最小值的排除仍依赖 C++／JavaScript 穷举；无限平铺论证也未整体形式化。 |
| [Friedman #17：七连方](combinatorics/friedman-17-heptominoes/README.md) | 核心结论完整形式化 | Lean 4.19 证明全部 108 种七连方的存在性，以及 4 种非平铺七连方的精确最小面积。 | 其余 104 种只证明了存在性，未声称其最小面积。 |
| [WOWII 232：半径、周缘与全支配数](combinatorics/wowii-232/README.md) | 部分形式化 | Lean 检查有限度量图证书可推出原界及加强界。 | 一般连通图中的证书构造由稿件论证，未在 Lean 中整体形式化。 |
| [WOWII 367：树的全支配数与度数众数](combinatorics/wowii-367/README.md) | 部分形式化 | Lean 检查计数假设下的唯一众数界，以及特定阶数反例和核心计数。 | 一般树到计数假设的推导、同构分类完备性仍由稿件给出。 |
| [WOWII 392(d)：二重支配与极大匹配](combinatorics/wowii-392d/README.md) | 主界已形式化 | Lean 形式化原式、极大匹配改进界及诱导子图表述。 | 取等族由稿件给出。 |
| [WOWII 392(f)：二重支配与二度顶点邻域](combinatorics/wowii-392f/README.md) | 部分形式化 | Lean 形式化反例族、31 顶点反例及无叶子情形的界；另附 Python 复核。 | 标记图等价表述由稿件给出。 |
| [WOWII 432(b)：叶子邻域与独立支配数](combinatorics/wowii-432b/README.md) | 主界与取等刻画已形式化 | Lean 形式化原界及二分、非二分情形的取等刻画。 | 支撑点分解公式由稿件给出。 |

详见各成果的 Lean 说明与公理审计；计算复核不等同于形式化证明。

### [OEIS A081097：双重取整数列的全参数递推分类](number-theory/oeis-a081097/README.md)

对每个非平方整数 m ≥ 2，本项目证明：

- **完整例外集。** 当阶数至多 m，且系数固定或以 m 为一个周期时，仿射递推恰在 m = 5、13 不存在；齐次递推恰在 m = 2、5、13 不存在。
- **自由选周期。** 有理仿射递推的最小阶总是 2；若要求整数系数，周期和阶数也能同时不超过 m。
- **核验。** [Lean 4 源码和复现说明](number-theory/oeis-a081097/lean/README.zh.md)覆盖上述结论；[两套独立脚本](number-theory/oeis-a081097/scripts/README.md)复核有限证书。

已有的 Pell 化简、m = 2、5、13 的单参数结果不计作本项目的新贡献；详见[先例与贡献边界](number-theory/oeis-a081097/PRIOR-WORK.md)。

### [Friedman #17：35 种自由六连方的最小辨识框](combinatorics/friedman-17-hexominoes/README.md)

确定了全部 35 种自由六连方的最小辨识框面积（15 至 22 格，框允许有孔），并给出基于平面铺砌的存在性定理。Lean 核验了 35 个上界见证及其中 5 个精确最小值；其余 30 个最小值的排除步骤由可复现的 C++／JavaScript 穷举完成。条目附论文、坐标数据、搜索代码和审查报告。

### [Friedman #17：七连方的辨识框与四个精确最小面积](combinatorics/friedman-17-heptominoes/README.md)

证明了全部 108 种自由七连方都存在辨识框（允许框有孔，面积至多 5,621 格），并确定四种非平铺七连方的最小面积依次为 **20、18、20、18 格**。存在性与四个最小值均通过端到端 Lean 4.19 核验，条目附论文、见证坐标、独立复算和先例比较。

### 新归档的 WOWII 图论成果

- [WOWII 232：半径、周缘与全支配数](combinatorics/wowii-232/README.md)
- [WOWII 367：树的全支配数与度数众数](combinatorics/wowii-367/README.md)
- [WOWII 392(d)：二重支配与极大匹配](combinatorics/wowii-392d/README.md)
- [WOWII 392(f)：二重支配与二度顶点邻域](combinatorics/wowii-392f/README.md)
- [WOWII 432(b)：叶子邻域与独立支配数](combinatorics/wowii-432b/README.md)
