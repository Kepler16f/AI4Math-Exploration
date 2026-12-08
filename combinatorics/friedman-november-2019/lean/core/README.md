# Machine-checked support for the universal low-mean width proof

The English proof is in `MEAN-THREE-PROOF.md`; the separate hand
audit is in `ADVERSARIAL-AUDIT.md`. This folder is a standalone Lean
4.19.0 project, pinned to mathlib revision
`c44e0c8ee63ca166450922a373c7409c5d26b00b`.

## Replay

In an environment with Elan and network access, from this folder:

```sh
lake update
lake exe cache get
lake build
```

With an already built cache at the pinned revision, set `LEAN_PATH`
to its packages' `.lake/build/lib/lean` directories (colon-separated)
and run `bash ./check-with-cache.sh`. That target accepts a path to the
Lean 4.19.0 executable in variable `LEAN`. It writes only an isolated
temporary build directory and prints the axiom dependencies. No
native code, enumerator, SAT proof, or custom trusted axiom is used.

## Checked declarations and trust boundary

- `GridIsland.lean`: `surviving_congruent_tile_reaches_wall`
  encodes grid cells and exact distinct-owner adjacency, proves
  bounded-wall-free-island exclusion by four outward rays, formally
  verifies grid-isometry span invariance, and constructs a contact
  path to the wall after deleting a tile.
- `CoreArithmetic.lean`: `DigonBudget.contact_bound` proves the
  recursive local estimate from explicit primitive Euler/face and
  singleton bounds. `contact_core_bound_sharp` and
  `mean_at_most_three_cutoff` check the exact aggregate inequalities
  and integral width cutoff.
- `ProfileAccounting.lean`: `contact_count`, `vertex_budget`
  and `contact_budget` derive the global cardinal accounting for
  finite sets of actual *unordered* pairs, not counts of unit arcs.
  `region_bound_from_packing` counts disjoint equal-area tile copies
  in a finite supplied box, counting the two endpoints once.
- `MaximalProfiles.lean`: `contained_in_maximal`,
  `surviving_endpoints_force_maximal`, and `toPartition` prove
  maximality, survival/deletion of endpoints, and distinct pair
  partition from finite laminar hypotheses.
  `width_from_laminar_contact_data` is the combined conditional
  endpoint and uses the exact natural `M=(4*D*D)/a-2`.

The formal proof does **not** implement plane graph topology, derive the
plane-map certificate (contraction, loop deletion, Jordan laminarity,
lifted grid geometry and face walk accounting) from an arbitrary grid
tiling, construct all local digon split certificates in Lean, or
formalize the strip-automaton/Presburger decision procedure. These
steps remain handwritten in the English proof. The conditional result
does not turn an unverified input tiling into a verified theorem.
