# WOWII 第 392f 题：反例族与无叶子情形

## LaTeX

WOWII-392f-manuscript.tex 是中文论文的完整源码。安装 TeX Live（含 XeLaTeX、TikZ 等宏包）和 Noto Serif CJK SC 字体，执行两次：

    xelatex -halt-on-error WOWII-392f-manuscript.tex

正文包含反例族、各参数的手算、无叶子情形的证明与强化，以及有叶子问题的标记图等价表述。

## Lean

此项目锁定 Lean 4.19.0 和 Mathlib v4.19.0。安装 elan 后，首次联网运行：

    lake update
    lake exe cache get
    lake build

入口：
- FamilyCounter392f.lean：Wow392f.Family.not_conjecture 是原命题的形式化否定；family_parameters、family_gap 对任意 k≥3 核验反例族的阶数、连通性、二重支配数、两个匹配数和修正项；counterexample31 核验 31 顶点反例。
- Leafless392f.lean：Wow392f.leafless_bound 证明最小度至少 2 时原式成立；leafless_saturation、leafless_maximal_matching 证明文中的加强界，min_degree_three_bound 证明最小度至少 3 时的匹配上界。
- Family392f.lean 内的九顶点局部下界以 Lean 内核核验的布尔检查证实。无限族由统一的数学推导得到，不是对 31 顶点图或图阶逐一穷举。
- 文件名带 392d 的支撑模块提供有限图参数、匹配、诱导子图和二分顶点覆盖所需的定义与引理。
- Counter392f.lean：单独的 31 顶点 Lean 证书，只需 Mathlib，不依赖无限族或 392d 代码。
- 论文中用于说明构造思路的标记图等价表述不单独形式化。
- lean-verification.txt：编译与 #print axioms 检查记录。

## 独立 Python 复核

    python3 verify_392f.py
    python3 verify_31_exact.py

前者核验构造和局部下界，后者直接独立计算 31 顶点反例的精确参数；这两个脚本都不属于 Lean 证明的前提。
