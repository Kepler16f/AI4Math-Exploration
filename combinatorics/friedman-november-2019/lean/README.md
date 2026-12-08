# Lean 4.19.0 覆盖与复现

- [四个正例](positive/README.md)：在 `positive/` 运行 `sh build.sh`。四个 `exists_tiling` 定理都从数学定义得出：逐格覆盖恰一次，允许旋转和反射，按单位边接触计算不同邻居，各指定度数等频。不使用 `native_decide`，不声称 Lean 证明了这些铺法的最小性。
- [直五连方归约](exclusions/I5Projection.lean)：真实铺法到有限搜索的归约已证明；否定 144 项布尔表另由 [Python 脚本](../scripts/check_I5_corner.py) 重验。[L 五连方归约](exclusions/L5Projection.lean)覆盖几何截断和邻接掩码，最后的大搜索仍为外部穷举。两份归约使用与 [core 项目](core/README.md) 相同的 Mathlib。获取缓存后，在 `core/` 运行 `lake env lean ../exclusions/I5Projection.lean` 和 `lake env lean ../exclusions/L5Projection.lean`。
- [平均度不超过三的界](core/README.md)：完整的有限轮廓计数核心；平面拓扑产生所需数据仍由论文给出。
- [边界计数](general/BoundaryCounting.lean)、[矩形内件至少四邻居](general/RectangularInterior.lean)和[最小性候选尺寸](general/MinimumDimensions.lean)：在 `general/` 中运行 `lean -o BoundaryCounting.olean BoundaryCounting.lean`、`LEAN_PATH=. lean RectangularInterior.lean`、`lean MinimumDimensions.lean`。
- [最终补充包](../scripts/friedman-verified-addendum.zip)含 P 五连方与 L 四连方证书复放（其中 L 四连方 159 个、P 五连方 120 个 CNF）、3 个内核核验的 P 五连方 CNF 以及多米诺骨牌的 Lean 模块和证书。LRAT 检查的是给定 CNF 无解，不等同于在 Lean 中证明整个铺砌语义到 CNF 的编码正确。
