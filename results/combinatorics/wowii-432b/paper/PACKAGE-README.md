# WOWII 第 432b 题：论文与 Lean 4 源码

- `WOWII-432b-manuscript.tex`：中文论文源码，包含全阶证明、两种取等条件以及按支撑点分解独立支配数的公式。
- `WOWII432b.lean`：完整形式化第 432b 题的不等式及两种取等条件，适用于至少三个顶点的有限连通简单图。
- `lean-toolchain`：Lean 版本固定为 4.19.0；不需要 Mathlib。
- `lean-verification.txt`：实际编译及公理依赖输出。

## 复现

论文用 XeLaTeX 编译两次。需要 Noto Serif CJK SC，另用标准 TeX Live 自带的 Latin Modern 和常用宏包。

```sh
xelatex -interaction=nonstopmode -halt-on-error WOWII-432b-manuscript.tex
xelatex -interaction=nonstopmode -halt-on-error WOWII-432b-manuscript.tex
lean -DwarningAsError=true WOWII432b.lean
```

## 对应的 Lean 定理

- `WOWII432b.Graph.conjecture432b`：原不等式。图用无重复的顶点列表以及对称、无环的邻接关系表示；距离是最短游走长度，独立支配数是最小独立支配集大小，负的距离奇偶修正用整数表示。
- `WOWII432b.Graph.equality_bipartite`：二分图取等的充要条件。
- `WOWII432b.Graph.equality_nonbipartite`：非二分图取等的充要条件。Lean 中用等价的局部条件表达 corona：每个非支撑点都是叶子，每个支撑点恰接一片叶子。

Lean 不依赖穷举，没有 `sorry`、`admit` 或额外声明的公理。公理核查仅列出 Lean 标准公理。论文第 4 节的附加分解公式保留为文字证明，未纳入 Lean 文件。
