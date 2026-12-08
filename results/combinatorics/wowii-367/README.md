# WOWII 367　树的全支配数与度数众数

[UHD 题库](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/)第 367 题考虑至少三个顶点的树，问度数 2 最常见时，全支配数是否至少为不同度数个数的 (4/3) 倍。这里的“最常见”有两种读法。

- 度数 2 是唯一众数时，稿件证明原界并给出取等例。
- 允许度数并列时，稿件给出 21 棵非同构反例的完整分类。4 阶只有路径 (P_4)，12 阶有 14 棵路径型核心和 6 棵三臂型核心。归档前已独立枚举 3 至 12 阶的 985 棵非同构树，复核得到了相同计数。

Gebendorfer 已公开证明唯一众数版并给出并列版反例。FlareZ123/sniper 于 2026 年 12 月 5 日已公开相同的 21 棵完整分类。本条目保存中文复证稿件及其部分形式化。[早期证明](https://github.com/google-deepmind/formal-conjectures/pull/7513) · [早期完整分类](https://github.com/FlareZ123/sniper/blob/75758a831b1921384eef2daa241421b6b7afa075/problems/wowii-367-degree-two-mode/im-results/independent-a68-extremizers.md#5-all-21-counterexamples-under-the-tied-mode-reading)

## 材料与复现

- [论文草稿 PDF](paper/WOWII-367-manuscript.pdf) · [LaTeX 源码](paper/WOWII-367-manuscript.tex) · [原始 LaTeX ZIP](paper/WOWII-367-LaTeX-source.zip) · [原始 Lean ZIP](paper/WOWII-367-Lean4.zip)
- 在 `paper/` 使用 XeLaTeX、Noto Serif CJK SC 和 Latin Modern，运行两次 `xelatex -interaction=nonstopmode -halt-on-error WOWII-367-manuscript.tex`。
- 在 `lean/` 使用 Lean 4.19.0，运行 `lean -DwarningAsError=true WOWII367.lean`。[覆盖范围](lean/README.md) · [原包验证日志](lean/verify.log)
- Lean 核验边计数假设下的唯一众数界、反例阶数的条件推导、指定例子和两类核心的编码计数。一般树与这些计数假设的连接，以及同构分类的完备性，由稿件提供。原包日志列出 `propext`、`Classical.choice` 和 `Quot.sound`。

## 归档来源

归档提交者为 [@shiroiyoru142857](https://github.com/shiroiyoru142857)。ChatGPT Dot 参与了研究与材料整理。 [原始仓库快照](https://github.com/shiroiyoru142857/wowii-367/tree/bc3e91252e1413ec4b26b7370be70396996e93b1)
