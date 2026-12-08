# WOWII 392(d)　二重支配与极大匹配

[UHD 题库](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/)第 392(d) 题为至少三个顶点的连通简单图提出二重支配数上界。稿件使用叶子集二重开邻域以外的诱导子图的匹配参数，并将原式第二个最大匹配数替换为最小极大匹配的大小，同时以叶子数替换原式中的最小度顶点数。

Ronak Patel 已公开原式及叶子数加强的手稿和 Lean 证明。Rithin Nagaraj 已公开原式及另一项闭邻域加强的 Lean 证明。[Patel 的论文与源码](https://github.com/ronak14p/wowii-392d-lean) · [Nagaraj 的 Lean 证明](https://github.com/rithinnagaraj/wowii-392d-proof/blob/432146ea1a7b7331d09c70920c2bf836ced7b798/WowII392d/Main.lean)

## 材料与复现

- [论文 PDF](paper/WOWII-392d-manuscript.pdf) · [LaTeX 主文件](paper/WOWII-392d-manuscript.tex) · [原始源码 ZIP](paper/WOWII-392d-LaTeX-and-Lean.zip)
- 在 `paper/` 使用 XeLaTeX 和 Noto Serif CJK SC，运行两次 `xelatex -halt-on-error WOWII-392d-manuscript.tex`。
- 在 `lean/` 使用 Lean 4.19.0 和 Mathlib v4.19.0，依次运行 `lake update`、`lake exe cache get`、`lake build`。首次获取依赖需要联网。
- `Wow392d.conjecture392d` 和 `Wow392d.conjecture392d_strengthened` 对应原式和改进界，`Wow392d.conjecture392d_induced` 给出诱导子图表述。取等族由论文提供。原包日志记录五个模块编译退出码为 0，以及三条主定理的标准公理依赖。[Lean 项目](lean/) · [原包验证日志](lean/lean-verification.txt)

## 归档来源

归档提交者为 [@shiroiyoru142857](https://github.com/shiroiyoru142857)。ChatGPT Dot 参与了研究与材料整理。 [原始仓库快照](https://github.com/shiroiyoru142857/wowii-392d/tree/a336c7ce936f7b3ae2e5ab5c08fdde82da1ee3b0)
