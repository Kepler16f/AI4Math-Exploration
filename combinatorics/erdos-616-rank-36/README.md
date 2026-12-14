# Erdős #616, rank 36: exact value

[返回 Erdős #616 项目总览](../erdos-616/README.md) · [论文 PDF](paper/manuscript.pdf) · [LaTeX 源码](paper/manuscript.tex)

## 结论与贡献

**一般 36 阶的精确值为 $t(36)=7$。** 对任意 36 一致集合族，如果每个并集至多为 105 点的非空子族都有公共点，那么整个集合族有一个大小至多为 7 的击中集。上界只需对至多七条边的子族检查该条件；经典下界构造满足原题的完整局部条件。不限制总点数，也不解决任意阶的原题。

新贡献是 36 阶的上界：利用最小交对周围的星形结构重定位，结合五项有限构型排除和一个计数矛盾，将上界从 8 降到 7。

- [主证明](paper/Shortest-route.md) · [原创性核查](paper/Originality36.md) · [对抗审查](paper/Audit-summary.md) · [Lean 精确值定理](lean/Rank36Certified.lean) · [独立证书验证器](scripts/AuditTrees/Independent.cpp)
- 胡天泽，AI4Math-Exploration。研究、写作与核验使用 ChatGPT（GPT-6.3 Astra Ultra）辅助。

## Verification scope

Lean checks the classical lower bound, compactness, the analytic reductions (including the exclusion of type `(7,7)`), and the final counting contradiction. The theorem `Rank36.t36_eq_seven_of_bare_checks` explicitly assumes five finite exclusions. Those exclusions were checked separately: the independent C++ verifier regenerates the admissible responses at each node in the certificate trees. The C++ verifier is not proved sound in Lean, so this is not an end-to-end Lean verification.

Run the Lean build with the pinned toolchain and mathlib:

```sh
cd lean
lake exe cache get
lake build
```

From the project directory, replay the exact searches, check the bundled certificate trees and run negative controls:

```sh
bash scripts/replay.sh
```

The replay requires C++17, Python 3 and standard shell tools.

## Credits

- The lower construction is from [Erdős, Hajnal and Tuza](https://doi.org/10.1016/0097-3165%2891%2990074-Q).
- The [originality review](paper/Originality36.md) documents related work by Davis and Blake Stone and the scope of the literature search. [Upstream source and license](scripts/UPSTREAM.md) are included for adapted code.
