# Erdős #616, rank 31: formalization and adversarial audit

[返回 Erdős #616 项目总览](../erdos-616/README.md) · [论文 PDF](paper/manuscript.pdf) · [LaTeX 源码](paper/manuscript.tex)

The rank-31 theorem concerns any 31-uniform
family, with no bound on its number of vertices and no geometric
representation hypothesis. It does not settle the all-rank problem.
It is distinct from the binary-projective result withdrawn from the repository.

## 结论与贡献

**Erdős #616 的一般 31 阶情形：\(t(31)=6\)。** 适用于任意规模的 31 一致超图，不要求射影结构；原题的其他阶未在此解决。新增部分是一个重复点计数矛盾，排除 Stone 的计算归约所强迫的混合构型，从而去掉总点数限制。

- [研究笔记](paper/Proof.md) · [对抗审查](paper/Validation.md) · [Lean 精确值定理](lean/Exact31.lean) · [复现脚本](scripts/replay-stone.sh)
- 胡天泽，AI4Math-Exploration。研究、写作与核验使用 ChatGPT（GPT-6.3 Astra Ultra）辅助。既有降维归约和计算证书归功于 Blake Stone；经典下界归功于 Erdős、Hajnal 和 Tuza。

## What Lean verifies

- The original vertex-budget condition and its equivalent finite-subfamily formulation; the upper bound also holds with the weaker local hypothesis that tests at most seven edges.
- Minimum pair size in a putative counterexample, the small-triple inequality, companion-star and exterior geometry, the derivation of repeated points from the pivot implication, and the new contradiction.
- The classical lower bound (an explicit admissible family with transversal number 6), independently of Stone’s inputs. Neither a 6-edge budget nor an 89-vertex budget suffices for the strengthened witness theorem.
- Passing from finite to arbitrary families, by formalized finite avoidance compactness.

The formal upper-bound statement takes Stone’s finite conclusions about companion overlaps, the pivot implication, and exclusion of a global all-balanced counterexample (weaker than Stone’s component theorem) as **explicit hypotheses**. These are not Lean axioms or `sorry` placeholders. The C++ certificate checker, its encoding, and the Fano enumerations have been reviewed and replayed separately, not verified end to end by Lean. `#print axioms` for the displayed Lean theorems lists only standard Lean foundations (`propext`, `Classical.choice`, `Quot.sound`); it does not discharge explicit hypotheses.

## Reproduce

Use Lean 4.36.0 (the included `lean-toolchain` selects it under elan).
With network access for fetching the pinned mathlib and its build cache:

```sh
cd lean
lake exe cache get
lake build
```

To reproduce Stone’s *separate* finite computation, run `bash scripts/replay-stone.sh` (requires Git, curl, gzip, GNU sha256sum, C++17 and Python 3). This fetches the immutable source, checks each listed Git blob and the decompressed proof-event SHA-256, replays the exact C++ verifier, compares its output, and runs both Fano checks. No vendored upstream code is required. Review the upstream derivation in addition to replaying the code.

## Credits

- Erdős, Hajnal and Tuza, [Local constraints ensuring small representing sets](https://doi.org/10.1016/0097-3165(91)90074-Q), provide the foundational bounds and lower-bound construction.
- Blake Stone’s [immutable rank-31 reduction](https://github.com/blakestone-x/math/tree/b8ae5f522b0b09efde8330a20f97182941fa734c/Erdos-616-rank-31) supplies the exchange, overlap, pivot and forced-mixed-quartet inputs. His [public research plan](https://github.com/blakestone-x/math/blob/ceaf4f369eda0ca41640563caa678b263f7445d7/RESEARCH_PLAN.md) already proposes recentering the star on the two companions. The new step is the repeated-point counting obstruction, not the reduction or the choice of that pair.

## Entry points
- [Exact31.lean](lean/Exact31.lean): definition of the actual optimal natural number and the exact equality, conditional only on the external input.

- [Original31.lean](lean/Original31.lean): canonical ground-set formulation and upper/lower results.
- [Rank31.lean](lean/Rank31.lean): strengthened witness and conditional upper.
- [StoneInputs.lean](lean/StoneInputs.lean): the exact externally supplied hypotheses, with their word-for-word cell-count counterparts in the verified bridge.
- [Thresholds31.lean](lean/Thresholds31.lean): validity for all uniform families holds precisely when the budgets are at least 7 members and at least 90 points, using the same external input for sufficiency. Necessity is unconditional.
- [LogicAudit.md](paper/LogicAudit.md), [StoneAudit.md](paper/StoneAudit.md), [Validation.md](paper/Validation.md): audit findings and reproduction boundaries.
