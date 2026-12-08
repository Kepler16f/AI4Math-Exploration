# WOWII 392(f)　二重支配与二度顶点邻域

[UHD 题库](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/)第 392(f) 题为至少三个顶点的连通简单图提出二重支配数上界。稿件构造含叶子的反例族。31 顶点实例给出左端 17 和右端 16，随分支数增加，违例差值无界。稿件还证明了最小度至少为 2 时的原界及加强界。

Ronak Patel 已公开 40 顶点反例和违例差值无界的反例族。本稿件采用相同的九顶点分支及另一种连接方式，得到 31 顶点实例。[早期反证手稿](https://github.com/ronak14p/wowii-392e-lean/blob/6f8839ef2ac17503b1db111d92362b7d306f1a63/paper.tex)

## 材料与复现

- [论文 PDF](paper/WOWII-392f-manuscript.pdf) · [LaTeX 主文件](paper/WOWII-392f-manuscript.tex) · [原始源码 ZIP](paper/WOWII-392f-LaTeX-and-Lean.zip)
- 在 `paper/` 使用 XeLaTeX、TikZ 和 Noto Serif CJK SC，运行两次 `xelatex -halt-on-error WOWII-392f-manuscript.tex`。
- 在 `lean/` 使用 Lean 4.19.0 和 Mathlib v4.19.0，依次运行 `lake update`、`lake exe cache get`、`lake build`。首次获取依赖需要联网。
- `Wow392f.Family.not_conjecture` 给出原题反证，`family_parameters`、`family_gap` 和 `counterexample31` 核验反例族及 31 顶点实例。`Wow392f.leafless_bound`、`leafless_saturation` 和 `leafless_maximal_matching` 处理无叶子的情形。标记图等价表述由论文提供。[Lean 项目](lean/) · [原包验证日志](lean/lean-verification.txt)
- 在 `scripts/` 运行 `python3 verify_392f.py` 和 `python3 verify_31_exact.py`，Python 3.12.14 复跑通过。前者输出三个实例的参数和违例差值 1、2、3，后者输出 31 顶点反例的精确不等式 17 > 16。[Python 脚本](scripts/)

## 归档来源

归档提交者为 [@shiroiyoru142857](https://github.com/shiroiyoru142857)。ChatGPT Dot 参与了研究与材料整理。 [原始仓库快照](https://github.com/shiroiyoru142857/wowii-392f/tree/c49d7dc00920450f0498f9e6facfa6be185cae7c)
