# Friedman #17：七连方的辨识框与四个精确最小面积

**作者：胡天泽（Tianze Hu）**

在 Friedman 2008 年的约定下，全部 **108 种自由七连方**都有面积不超过 **5,621 格**的辨识框。框须边连通、可以有孔；旋转、镜像和平移视为同类。辨识要求目标的**最大非重叠装填份数**为正，且**任何其他大小**的连通多连方都不与它并列。

| 非平铺七连方 | 行坐标（斜线分行） | 最小面积 |
|---|---|---:|
| Sicherman t7-31 | `#.../#.../####/.#..` | 20 |
| Sicherman t7-86 | `#...#/#####` | 18 |
| Sicherman t7-107 | `.#../####/.#../.#..` | 20 |
| 有孔七连方 | `###/#.#/.##` | 18 |

四个最小框都恰装两份目标。其余 104 种只证明存在性，不声称已求出最小面积。

- [论文](paper/manuscript.pdf) · [LaTeX 源码](paper/manuscript.tex) · [见证图集](paper/atlas.pdf)
- [先例与贡献边界](PRIOR-WORK.md) · [见证坐标](reproduction/minima-witnesses.json) · [独立复核](reproduction/README.md)
- [完整 Lean 证明](lean/H19AllExact.lean) · [公理审计](lean/H19AllExact.log)

Lean 4.19 证明了全部 108 种的存在性和四个精确最小值，包含分类覆盖、铺砌证书提升、候选生成完备性、装填测试等价性和有限排除。有限计算使用 `native_decide`，依赖 `Lean.ofReduceBool`，不依赖外部 C++ 枚举结论或 `sorry`。

## 复现

在 [lean/](lean/) 使用 `lean-toolchain` 指定的 Lean 4.19.0：

```sh
lake exe cache get
lake build
lake env lean H19AllExact.lean
```

最后一条输出 `F17.H19AllExact.four_exact_minima` 和 `F17.HepAll.all_heptominoes` 的公理依赖。独立 C++ / Python 搜索见 [reproduction/](reproduction/README.md)。

论文写作过程中使用了 ChatGPT 6.2 Astra 辅助生成文本。

[同系列：六连方最小面积分类](../friedman-17-hexominoes/README.md)
