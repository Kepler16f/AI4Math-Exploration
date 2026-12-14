# Adversarial review summary

1. **Mathematical scope and dependencies.** Checked the empty-family
   convention (at most seven), finite avoidance compactness, duplicate
   labeled edges, and the transfer from the seven-edge local hypothesis
   to the original problem. Reviewed representative geometry and scope
   against the earlier local-transversal work. The cap-14 proof is the
   preferred dependency graph: the late types are not used inside the
   analytic (7,7) closure, and cap 11 is not assumed here.
2. **Search and certificate soundness audit.** Checked downward-only
   pruning, handling of inconclusive budget/depth cutoffs, complete
   partitioning of admissible ban and witness counts, arithmetic and
   mask bounds, and treatment of repeated labels. Independently
   replayed all five primary exclusions as explicit trees. The
   standalone validator independently generates the full responses
   at each ban from the mathematical trace constraints instead of
   using inherited generator options. It accepted all 1,023 primary
   ban nodes and their 1,018 child responses. Across all eight trees
   (including the alternate routes), the bundled log counts
   1,604 ban nodes and 1,596 child responses. Missing a child,
   invalid ban size, duplicate cell, over-capacity ban, and wrong
   response were each rejected in deliberately damaged certificates.
3. **Lean scope and boundary.** Clean Lake build verified the
   mathematical reductions, the old-example lower bound, the
   analytical closure of (7,7), and the final double count. It did
   not execute or verify the C++ tree validator. The exact equality
   has the explicit finite-search hypotheses shown in BareChecks.
   Printed axiom lists show only standard Lean foundations, not a
   discharge of theorem parameters.

No unresolved gap was found in these internal adversarial passes.
They do not replace public mathematical review.
