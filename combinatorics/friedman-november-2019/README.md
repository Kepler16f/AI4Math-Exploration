# Friedman 2019 年 11 月：矩形多连方铺砌的平衡邻接谱

**作者：胡天泽（Tianze Hu）**。公开研究稿，尚未经过同行评审。写作使用 GPT‑6.2 Astra（ChatGPT）辅助。

## 问题与结果

在 [2019 年 11 月原题](https://erich-friedman.github.io/mathmagic/1119.html) 中，两个铺片共享至少一条单位边才算相邻；平衡指每种指定的邻居数出现同样多次。原题有限矩形表中的 **28 个问号全部判定**：4 项可行、24 项不可行。四个可行项的最小矩形如下（允许旋转）：

| 铺片 | 邻接度集合 | 最小矩形 |
| --- | --- | --- |
| L 四连方 | {4,5} | 12 × 12 |
| L 四连方 | {4,6} | 16 × 19 |
| P 五连方 | {3,5} | 10 × 18 |
| L 五连方 | {4,5} | 14 × 20 |

[Friedman #32](https://erich-friedman.github.io/mathmagic/unsolved.html) 单列的五个 L 四连方条件也全部判定。其中四项不可行；唯一可行的 {2,3,5,6} 恰有 8 × 18、9 × 16、12 × 12 三种尺寸。论文另汇总矩形铺片、低平均邻接度等一般情形的成果。不声称统一分类了任意多连方，亦不包括原月题的无限条带附问。

## 材料与核验

| 材料 | 入口 |
| --- | --- |
| 论文与铺图 | [论文 PDF](paper/manuscript.pdf) · [LaTeX](paper/paper.tex) · [四个铺图的坐标](paper/data/) |
| 复现与证书 | [运行命令](scripts/README.md) · [完整复现包](scripts/balanced-polyomino-tilings-proof-and-source.zip) · [最终核验补充包](scripts/friedman-verified-addendum.zip) |
| Lean 形式化 | [构建及覆盖说明](lean/README.md) · [四个正例](lean/positive/README.md) · [几何排除审查](audit/EXCLUSIONS.md) |

Lean 内核端到端核验四个正例的铺砌存在性。P 五连方 120 个、L 四连方 159 个有限无解公式通过 Lean 实现的 LRAT 检查器复验；公式无解与几何编码正确是两件事。最小性和全尺寸排除仍有部分依赖手写归约及外部穷举，详见论文第 5 节和最终核验补充包。
