# Lean 4 review of the general rank-36 proof

## What is checked by Lean

- The original 105-point support predicate and the weaker version using at most seven edges; the lower construction with transversal number exactly seven.
- Reduction to a finite edge-critical family, the pair-intersection lower bound, minimum-pair existence, the small-triple inequality, prescribed thin traces, and the edge-critical pair upper bound 14.
- Existence and structure of an eight-companion star, disjoint off-anchor parts, repeated-point/spread bound, re-centering at saturation, and the one-point exchange strengthening from 7 to 8 under the five-point projection cap.
- A bridge for the added mathematical tests in the finite checker: prescribed distinct-pivot companions enter the same star and are retained after transfer.
- The all-(4,4) projected contradiction. The final Lean proof uses an independently derived lower bound of 118 triple incidences on each shore and the upper cap of 224 across the two shores.
- A proved existence of the least universal bound `t36`, an unconditional `t36_ge_seven`, and an exact equality `t36_eq_seven` given the explicitly stated external obligations. The reduced interface `t36_eq_seven_reduced` uses the Lean exchange to avoid taking a separate (4,5) exclusion as input.

The prior rank-31 Lean files were adapted for some general cardinality arguments; the rank-36 Lean proof does not assert or rely on the rank-31 exact-value theorem as an axiom.

## What remains separately checked

The finite C++ searches are not Lean programs with a proved soundness connection to the exact exclusion statements. Their outputs and negative controls are separate from the Lean build. The original staging interface exposed the (7,7) closure separately. The preferred interface in Rank36Certified.lean proves that closure in Lean and retains only the five finite exclusions as external statements. See [Shortest-route.md](../paper/Shortest-route.md). `#print axioms` showing only standard Lean foundations does not discharge theorem parameters.

No additional axiom, `sorry` or `native_decide` is used in the checked proof files. The formal equality is not advertised as end-to-end Lean verification.

## Build

Lean 4.36.0 and mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842. In this directory, with elan and network access for dependencies:

    lake exe cache get
    lake build

The preferred theorem entry point is `Rank36Certified.lean`. The C++ reproducers and mathematical provenance accompany the separately audited proof.
