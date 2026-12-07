# AI4Math-Exploration

这个仓库记录我们如何用 AI 辅助探索数学问题，并发布可独立核验的成果。每项成果按学科和问题编号归档，计划提供论文或研究笔记、可复现的验证脚本，以及对应的 Lean 4 形式化代码。每项成果会分别标明证明、计算复核和形式化的覆盖范围；尚未完成的验证不会写成已完成。

This repository documents AI-assisted mathematical exploration. Published entries will pair papers or research notes with reproducible verification scripts and corresponding Lean 4 formalizations, with the scope of each explicitly stated.

## 浏览与参与

- [成果索引](results/README.md)：按学科浏览，跨学科成果只保留一份正文。
- [归档模板](templates/result/README.md)：新成果从这里开始。
- [贡献与发布规范](CONTRIBUTING.md)：核验、复现与发布流程。
- [项目贡献者](CONTRIBUTORS.md)：项目署名与分工。

## 已发布成果与贡献

### [OEIS A081097：双重取整数列的全参数递推分类](results/number-theory/oeis-a081097/README.md)

对每个非平方整数 m ≥ 2，本项目证明：

- **完整例外集。** 当阶数至多 m，且系数固定或以 m 为一个周期时，仿射递推恰在 m = 5、13 不存在；齐次递推恰在 m = 2、5、13 不存在。
- **自由选周期。** 有理仿射递推的最小阶总是 2；若要求整数系数，周期和阶数也能同时不超过 m。
- **核验。** [Lean 4 源码和复现说明](results/number-theory/oeis-a081097/lean/README.zh.md)覆盖上述结论；[两套独立脚本](results/number-theory/oeis-a081097/scripts/README.md)复核有限证书。

已有的 Pell 化简、m = 2、5、13 的单参数结果不计作本项目的新贡献；详见[先例与贡献边界](results/number-theory/oeis-a081097/PRIOR-WORK.md)。

### [Friedman #17：35 种自由六连方的最小辨识框](results/combinatorics/friedman-17-hexominoes/README.md)

确定了全部 35 种自由六连方的最小辨识框面积（15 至 22 格，框允许有孔），并给出基于平面铺砌的存在性定理。Lean 核验了 35 个上界见证及其中 5 个精确最小值；其余 30 个最小值的排除步骤由可复现的 C++／JavaScript 穷举完成。条目附论文、坐标数据、搜索代码和审查报告。

### [Friedman #17：七连方的辨识框与四个精确最小面积](results/combinatorics/friedman-17-heptominoes/README.md)

证明了全部 108 种自由七连方都存在辨识框（允许框有孔，面积至多 5,621 格），并确定四种非平铺七连方的最小面积依次为 **20、18、20、18 格**。存在性与四个最小值均通过端到端 Lean 4.19 核验，条目附论文、见证坐标、独立复算和先例比较。
