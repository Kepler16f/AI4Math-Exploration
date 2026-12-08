# WOWII 432(b)　叶子邻域与独立支配数

[UHD 题库](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/)第 432(b) 题用叶子的开邻域和距离奇偶差给出连通简单图的独立支配数上界。原题要求至少四个顶点。本稿覆盖至少三个顶点，给出二分图和非二分图各自的取等充要条件，以及按支撑点分解独立支配数的公式。

Shlok Bendkule 已公开至少三阶的原界证明，并给出四类取等例。[早期证明](https://github.com/l4rp7/formal-conjectures-proofs/blob/b7694acdefb4b59bfd1dc1c069f40f6b86070332/open_resolutions_dec2026/2026_WOWII_Conjecture_432b_LaTeX.tex)

## 材料与复现

- [论文 PDF](paper/WOWII-432b-manuscript.pdf) · [LaTeX 主文件](paper/WOWII-432b-manuscript.tex) · [原始源码 ZIP](paper/WOWII-432b-LaTeX-and-Lean.zip)
- 在 `paper/` 使用 XeLaTeX、Noto Serif CJK SC 和 Latin Modern，运行两次 `xelatex -interaction=nonstopmode -halt-on-error WOWII-432b-manuscript.tex`。
- 在 `lean/` 使用 Lean 4.19.0，运行 `lean -DwarningAsError=true WOWII432b.lean`。原式和两条取等刻画分别对应 `WOWII432b.Graph.conjecture432b`、`equality_bipartite` 和 `equality_nonbipartite`。分解公式由论文第 4 节提供。日志列出 Lean 标准公理依赖。[Lean 源码](lean/WOWII432b.lean) · [原包验证日志](lean/lean-verification.txt)

## 归档来源

归档提交者为 [@shiroiyoru142857](https://github.com/shiroiyoru142857)。ChatGPT Dot 参与了研究与材料整理。 [原始仓库快照](https://github.com/shiroiyoru142857/wowii-432b/tree/0330bd42d0c589fb9de9c6ad1f93a79a9ba31ea7)
