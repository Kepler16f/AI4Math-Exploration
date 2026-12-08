# A081097: Lean 4 formalization

Use Lean 4.19.0 with Elan (the version is pinned in `lean-toolchain`). Mathlib is pinned to commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`; transitive dependencies are pinned in `lake-manifest.json`.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The source tree excludes downloaded dependencies and their build cache. The linked research note and this formalization have not undergone independent peer review. See [Prior work](../PRIOR-WORK.md) for attribution and scope.

## Definitions

- `FloorSol m n` is the original nested-floor equation over the reals, with the floor results compared as integers. The sequence theorems list exactly its positive integer solutions, in strictly increasing order, indexed starting at zero.
- The hypotheses `2 ≤ m` and `∀ q : ℕ, m ≠ q^2` specify a positive nonsquare parameter.
- Recurrence order means a bound on the maximum lag, not a lower bound on the last nonzero coefficient. A specified period is a period, not necessarily the least one. `Eventually` allows an arbitrary starting index.
- Integer affine coefficients consist of weights and a possibly nonzero additive term. The rational/real and integer assertions have separate types.
