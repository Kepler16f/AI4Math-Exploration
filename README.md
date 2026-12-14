# AI4Math-Exploration

这个仓库记录 AI 辅助的数学探索。成果按学科和问题编号归档，提供论文或研究笔记、复现材料及 Lean 4 代码。索引分别标明每项结果的范围、形式化覆盖和仍需外部计算或手写证明的部分。

This repository documents AI-assisted mathematical exploration. Each entry states what was proved, how to reproduce the checks, and what Lean does and does not cover.

## 浏览与参与

- [归档模板](templates/result/README.md) · [贡献与发布规范](CONTRIBUTING.md) · [项目贡献者](CONTRIBUTORS.md)
- [草稿区](draft/README.md)与下列已归档成果分开。跨学科成果只保留一份正文。

## 已发布成果与贡献

「形式化核验」只指表中明确列出的内容。Lean 实现的证书检查器验证给定证书，不自动证明外部搜索和建模的完整性。文献先例、定理名和构建命令详见各项目页。

### 组合数学

| 成果 | 结论与贡献 | 形式化核验及边界 |
| --- | --- | --- |
| [Erdős #616：一般 31 阶的精确值](combinatorics/erdos-616-rank-31/README.md) | 证明 $t(31)=6$，不限制总点数；新增解析计数排除 Stone 归约留下的混合构型。不解决其他阶。 | Lean 核验解析证明、经典下界和局部阈值的反例；上界显式依赖 Stone 的三项计算归约，固定版本已复跑。 |
| [Erdős #616：一般 36 阶的精确值](combinatorics/erdos-616-rank-36/README.md) | 证明 $t(36)=7$，不限制总点数；结合新的星形重定位论证与精确有限排除，将该阶上界从 8 降到 7。不解决任意阶原题。 | Lean 核验下界和解析推导；五项有限排除仍是显式前提，由独立 C++ 检验器逐节点复验证书。 |
| [Friedman 2019 年 11 月：矩形多连方铺砌的平衡邻接谱](combinatorics/friedman-november-2019/README.md) | 原表 28 个问号全部判定：4 项可行并确定最小矩形，24 项不可行；另判定 Friedman #32 的五项条件。 | 四个正例的存在性通过 Lean 内核核验；279 个有限无解公式通过 Lean 的 LRAT 检查器复验。部分几何归约与最小性仍依赖手写证明和外部穷举。 |
| [Friedman #17：35 种自由六连方的最小辨识框](combinatorics/friedman-17-hexominoes/README.md) | 确定全部 35 种的最小辨识框面积（15 至 22 格，允许有孔），并给出基于平面铺砌的存在性定理。 | Lean 核验 35 个上界见证及 5 个 15 格的精确最小值。其余 30 个最小值的排除用 C++／JavaScript 穷举；无限平铺论证未整体形式化。 |
| [Friedman #17：七连方的辨识框与四个精确最小面积](combinatorics/friedman-17-heptominoes/README.md) | 证明全部 108 种自由七连方都存在辨识框，面积至多 5,621 格；四种非平铺七连方的精确最小面积为 20、18、20、18 格。 | 存在性和上述四个最小值经过 Lean 4.19 核验，其中有限计算使用 `native_decide`。其余 104 种未声称求得最小面积。 |
| [WOWII 392(d)：二重支配与极大匹配](combinatorics/wowii-392d/README.md) | 在已有原界与叶子数加强的基础上，以最小极大匹配替换原式第二个最大匹配参数，并给出诱导子图表述。 | 原式、改进界和诱导子图表述已形式化；取等族由稿件给出。 |
| [WOWII 432(b)：叶子邻域与独立支配数](combinatorics/wowii-432b/README.md) | 复证至少三阶连通图的原界，分别刻画二分与非二分图的取等条件，并给出按支撑点分解的公式。 | 原界和两类取等刻画已形式化；支撑点分解公式由稿件给出。 |

### 数论

| 成果 | 结论与贡献 | 形式化核验及边界 |
| --- | --- | --- |
| [OEIS A081097：双重取整数列的全参数递推分类](number-theory/oeis-a081097/README.md) | 对所有非平方参数，确定固定系数或指定周期、阶数受限时的例外集；自由选周期时，有理仿射最小阶恒为 2，整数系数可同时控制周期和阶数。经典 Pell 化简及已有单参数结论不计作新增贡献。 | Lean 覆盖取整等价、全参数分类、递推存在性和所列特殊参数最小阶，两套脚本复核有限证书。一般参数的最简生成函数不在主张范围内。 |
