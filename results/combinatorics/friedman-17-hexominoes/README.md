# Friedman #17：35 种自由六连方的最小辨识框

论文作者：**Tianze Hu**。这是仓库公开稿，不代表已经过同行评审。

我们确定了 [Friedman 的第 17 题](https://erich-friedman.github.io/mathmagic/unsolved.html) 中全部 35 种自由六连方的最小辨识框面积。框须边连通、允许有孔，比较对象不限于六连方。最小面积 15、16、17、18、19、20、22 格分别对应 5、16、8、1、3、1、1 种形状。论文另给出基于平面铺砌的存在性定理。

- [**论文 PDF**](paper/Friedman17-Manuscript.pdf)：35 个最小框图和一般存在性论证。paper/ 含 LaTeX、图集生成程序和坐标。
- [**Lean 源码**](lean/README.md)：Lean 4.19 源码，详见该目录的 README.md 和 axioms.log。
- [**对抗审查**](audit/AuditMath.md)：对抗审查报告、关键复跑日志和独立几何校验器。
- [**复现数据与脚本**](reproduction/README.zh.md)：35 项数据、原生搜索、日志和复现指令。baseline/ 是历史快照，不是最终的最小面积表。

## 快速复核

在本目录运行：

    python3 quick_verify.py
    python3 audit/independent.py
    sha256sum -c SHA256SUMS

前两项检查坐标、形状覆盖、标记放置及见证；不会重新跑完整负例穷举。前者还重生成图集，后者用另一种子集枚举法和形状放置法分别核对全部 35 个上界见证，以及 E 在 20、21 格时记录的 248 个竞争形状。

## Lean 与原生计算的边界

Lean 检查的模块和公理审计见 lean/README.md。除一般下界覆盖的情形，证明“更小的框不存在”仍需论文的完备性论证和 C++/JavaScript 穷举；**35 个精确最小值不是全部由 Lean 得出**。排除的复现命令位于 reproduction/baseline/search/README.md 和 reproduction/followup/REPLAY.md。

重编译论文：进入 paper/，运行 python3 make_atlas.py 和 tectonic manuscript.tex。
