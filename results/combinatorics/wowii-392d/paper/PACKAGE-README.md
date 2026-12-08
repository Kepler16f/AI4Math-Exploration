# WOWII 第 392d 题：证明与复现

题目出自 University of Houston–Downtown 的 *Written on the Wall II*。设 \(G\) 是任意有限连通简单图，顶点数大于 2。以 \(P\) 表示叶子集、\(A_\delta\) 表示最小度顶点集，以 \(N\) 表示开邻域的并。原式为

\[
\gamma_2(G)\le \mu(G)+\mu(G[V\setminus N(N(P))])+|A_\delta|.
\]

其中二重支配只要求未入选顶点至少有两个不同的入选邻点。论文同时给出更强的界和取等族。

## LaTeX

`WOWII-392d-manuscript.tex` 为独立中文源码。需要 XeLaTeX、Noto Serif CJK SC 和标准 TeX Live 宏包。运行两次：

```bash
xelatex -halt-on-error WOWII-392d-manuscript.tex
xelatex -halt-on-error WOWII-392d-manuscript.tex
```

## Lean 4

用 elan 安装 Lean；本项目锁定到 Lean 4.19.0 和 Mathlib v4.19.0。首次构建需要联网：

```bash
lake update
lake exe cache get
lake build
```

- `HallCover392.lean`：由 Mathlib 的有限 Hall 婚配定理构造二分图的顶点覆盖，并构造一份同样大小的匹配。
- `DemandCore392.lean`、`Demand392.lean`：用包含高需求顶点的极大独立集构造二分图，并满足余下支配需求。
- `Wow392d.lean`：用 Mathlib 的 `SimpleGraph` 表示图；`Wow392d.conjecture392d` 证明原题，`Wow392d.conjecture392d_strengthened` 证明论文的改进界。
- `Induced392.lean`：证明限制图与 Mathlib 的诱导子图匹配数相同，并给出使用 `SimpleGraph.induce` 的原题版本 `Wow392d.conjecture392d_induced`。
- `lean-verification.txt`：本交付版的构建日志和主定理的公理依赖检查。

Lean 使用原顶点类型上的限制图来表达诱导子图的匹配数：只保留两个端点都在指定集合中的边。留在顶点类型中的额外孤立点不参与匹配，不改变匹配数。论文另有取等族和示例；Lean 核验的范围是全阶原式和改进界，不包含这些例子。
