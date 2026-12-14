# Lean 4 核验范围

工具链为 Lean 4.36.0，Mathlib 固定于 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。在本目录执行：

```sh
lake exe cache get
lake build
```

- **5 维精确值：** `Erdos616Projective.Upper.upper5` 证明任意二元五维族的上界；`Erdos616Projective.FiveExact.sharpness_witness` 在 34 维二元空间构造达到上界的族，核验五维列举、局部条件及最小击中数等于 3。`Erdos616Projective.FiveExact.exact_five` 在同一模型中联结普遍上界与见证的下界。另有独立 Mathlib 上界 `Erdos616Projective.Five.upper`。
- **7、9 维上界：** `Erdos616Projective.Upper.upper7`、`upper9` 分别证明 15、31 的普遍上界。`RankStructure.seven`、`nine` 核验四成员空交时并集超出阈值的情形。
- **7、9 维构造的组成部分：** `HardCore.packing` 形式化有限图的概率选择（以精确整数质量表述）；`RankDP.kernel_bound` 和 `sevenUnion`、`nineUnion` 核验计数递推与联合界；`SmallCut.dp_step` 在实际二元向量空间中核验选择递推所需超平面的双计数；`PackingBounds.sevenFromCounts`、`nine` 在相应几何计数前提下产出独立集。`Fibres.fibre_formula` 核验纤维计数，`projective_union_large` 核验五个本地法向量特殊情形的有限求和。
- **边界：** 7、9 维下界尚未端到端连接为一个 Lean 定理。将实际 Grassmann 图的完整避点计数接入递推、最小空交子族在五个及更多成员时的完整几何归约，仍引用[手写证明](../paper/proof.md)。与不限结构的 Erdős #616 整题区分。

已列出的主要定理只使用 Lean 的标准公理 `propext`、`Classical.choice`、`Quot.sound`；没有 `sorry`、自定义证明公理或 `native_decide`。阈值检查采用精确整数运算。
