# Rank 36: the audit's shorter proof route

The numerical value is seven for the original problem. The machine-checked
exact-value theorem is Rank36.t36_eq_seven_of_bare_checks. It takes the
rank-specific outcomes of the finite local searches as its only external
input, through the explicit predicate BareChecks. It does not treat the
executables as Lean axioms or derive their soundness from matching stdout.

1. **Classical example.** Rank36Lower formalizes the Erdős–Hajnal–Tuza
   core construction H(36,19,13) with 23 private points per edge. The
   covering number is exactly seven and the whole local condition holds.
2. **Geometric reductions.** After finite avoidance compactness and
   taking an edge-critical counterexample, Lean derives minimum
   intersection eight, minimum-pair existence, the small-triple inequality,
   prescribed thin traces, a distinct-pair cap of fourteen, and both
   the eight-companion geometry and the repeated-point bound of seven.
   For two distinct-pivot companions, projection overlaps differ by at
   most one and their sum is the pair intersection.
3. **Early finite exclusions.** local36.cpp removes (6,7), (6,6) and
   (5,6), in that order. Only necessity conditions on local trace
   cardinalities are imposed; no ground-size bound is used.
4. **Analytic closure of (7,7).** Rank36.closure77 now checks this step
   entirely in Lean. It uses only the early exclusions, not any late
   exclusion or a cap of 11. A duplicate companion pair forces a rigid
   22-point core; finite pivot changes and minimizing overlap with a
   specified seven-set realize every 15-subset of the core. Four such
   traces yield a forbidden empty-intersection local family. There is
   no hidden external common point, as checked in Rank36NoExterior.
5. **Late finite exclusions.** bare.cpp keeps the Lean-verified
   distinct-pair cap of fourteen, assumes the four preceding exclusions,
   and removes (4,5) then (5,5). Thus the handwritten 13/12/11 cap
   refinements in the alternate route are not inputs of this
   proof route. Rank36TransferGates verifies the mathematical
   synchronization used in the late searches. The correctness of the
   finite-search mechanics is externally audited, not a Lean theorem.
6. **Closing contradiction.** The remaining type (4,4) implies at most
   four points per triple of eight companions, hence at most 224 triple
   incidences. Rank36Close counts the incidences by column degrees,
   showing at least 118 per shore, at least 236 total. Contradiction.
   The simpler analytic count forcing all positive degrees to be five
   at equality is also in the original proof note.

These steps establish the unconditional mathematical result by combining
a kernel-checked analytic chain with checked exact finite computations.
The Lean theorem alone is conditional on the finite statements.
