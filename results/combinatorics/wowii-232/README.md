# WOWII 232　半径、周缘与全支配数

[UHD 题库](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/)第 232 题问连通简单图的全支配数是否至少为图的半径与到周缘的最大距离之和的一半。稿件在至少两个顶点的情形给出全阶组合证明、三点界、奇数全支配数的加强界及无限取等族。

FlareZ123/sniper 已公开原题的全阶解析证明，包含奇数加强界。Henning–Yeo 的期刊论文解决了相邻的第 233 题。[早期 232 证明](https://github.com/FlareZ123/sniper/blob/3bc4c89ab58d058f04478ca00555fd604cbe44c3/problems/wowii-232-radius-periphery/im-results/metric-terminal-path-agent49.md) · [233 的期刊证明](https://doi.org/10.1016/j.dam.2014.03.013)

## 材料与复现

- [论文 PDF](paper/WOWII-232-manuscript.pdf) · [LaTeX 主文件](paper/WOWII-232-manuscript.tex) · [原始源码 ZIP](paper/WOWII-232-LaTeX-and-Lean.zip)
- 在 `paper/` 使用 XeLaTeX 和 Noto Serif CJK SC，运行两次 `xelatex -interaction=nonstopmode -halt-on-error WOWII-232-manuscript.tex`。
- 在 `lean/` 使用 Lean 4.19.0，运行 `lean -DwarningAsError=true WOWII232.lean`。`WOWII232.FiniteMetric.wowii232_of_certificate` 核验从证书推出原式及加强界。任意连通图中的证书构造由稿件提供。[Lean 源码](lean/WOWII232.lean) · [原包验证日志](lean/lean-verification.txt)
- 在 `scripts/` 运行 `python3 verify_spiders.py`。Python 3.12.14 复跑通过。脚本输出 10 行，第一例为 13 顶点且精确全支配数为 6。[Python 脚本](scripts/verify_spiders.py)

## 归档来源

归档提交者为 [@shiroiyoru142857](https://github.com/shiroiyoru142857)。ChatGPT Dot 参与了研究与材料整理。 [原始仓库快照](https://github.com/shiroiyoru142857/wowii-232/tree/13137d919eea869545447c1086cf783300502d3d)
