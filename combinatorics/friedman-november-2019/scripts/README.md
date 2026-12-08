# 复现入口

- 在项目目录运行 `python3 lean/positive/generate.py --check`：独立检查四组铺图的精确覆盖、全等与各邻接度计数，并比对生成的 Lean 证书源码。
- 运行 `python3 scripts/check_I5_corner.py`：独立搜索并排除 144 个截断尺寸。预期报告全部拒绝；数学归约见 [审查说明](../audit/EXCLUSIONS.md)。
- [论文、Lean 和精确搜索复现包](balanced-polyomino-tilings-proof-and-source.zip)：含 28 项逐条问题索引、Friedman #32、广义多连方结果的验证代码及历史审查包。解压后按其中的 README 操作；[在线复现包指南](replay-bundle-guide.md)是该说明的副本。
- [最终核验补充包](friedman-verified-addendum.zip)：完整的 279 项 P 五连方与 L 四连方 SAT 无解证书核验清单、构造与校验程序、五连方几何归约，以及多米诺骨牌检查。SAT 重算需要 Python、补充包内固定的 PySAT 版本、支持 LRAT 的 CaDiCaL 和 Lean 4.19.0。程序会重新生成大证书，实际运行时间随机器而异。
- 执行 `cd scripts && sha256sum -c SHA256SUMS` 可检查两个原始复现包的发布版本。
