# Adversarial audit: quantifiers and analytic argument

**Result.** No counterexample or logical gap was found in the analytic conclusion from Stone's stated inputs. This is not a machine verification of the external certificate algorithms.

## 1. Scope: weaker premise, stronger theorem

[Problem 616](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/616.lean) asks about every subhypergraph on at most 90 vertices at rank 31. Equivalently, each nonempty family of edges with union of size at most 90 has a common point. The equivalence holds by taking its union as vertex set; isolated vertices do not affect a transversal. Even on an infinite ambient set there are only finitely many distinct edges in a finite union. Copies of identical edges do not affect either condition. The empty family has transversal number zero, so the desired upper conclusion is **at most six**.

The upper proof uses only subfamilies of at most seven edges, as does [Stone's rank-31 reduction](https://github.com/blakestone-x/math/blob/b8ae5f522b0b09efde8330a20f97182941fa734c/Erdos-616-rank-31/README.md). This is a genuinely weaker premise: all 31-subsets of 35 points satisfy the seven-edge test since seven complements cover at most 28 points, yet the entire family has empty intersection on 35 points. The lower example must therefore pass the unrestricted local test, not merely the seven-edge test.

## 2. Quantifier and arithmetic checks

- The avoidance of every set of size at most six is exactly the negation of existence of an at-most-six transversal. Compact31 reduces an infinite family with this avoidance property to a finite subfamily. At the inductive step fix one edge A and, for each x in A, take a witness for the family of edges avoiding x with the budget reduced by one. Every putative transversal must hit A at some such x; deleting x then fails on the corresponding witness. The local and uniform conditions descend to subfamilies.
- Prelude31 derives the seven-point pair lower bound and the small-triple inequality from the stated premises, without requiring labels to be distinct. In particular repeated labels in a triple give a common trace of at least seven and cannot trigger the small-triple premise. The inequality uses the two overlaps sharing the first argument; no orientation switch is implicit.
- In Finish, RepeatOn counts points of R in two distinct indexed rows. Avoidance makes the seven traces on the new pair disjoint, not just pairwise different. Their common lower bound is min(7,m−6), with 7 ≤ m ≤ 31. For m = 8,...,12, seven such traces would have at least 7(m−6) > m points. For m ≥ 13 they would have at least 49 > m. At m = 7 they are disjoint singletons, hence cover the new intersection. This is exactly the Star predicate with the separate hypothesis that the pair intersection has size seven. No cardinality bound on the entire ground set is used.
- The projection conclusion must hold for **every** star on the new pair, not merely one selected star. The [pivot lemma](https://github.com/blakestone-x/math/blob/b8ae5f522b0b09efde8330a20f97182941fa734c/Erdos-616-rank-31/forced-34.md) starts from arbitrary choices. Its degree argument is made before imposing the all-(4,4) restriction, so it can be used on an arbitrary star. Mixing the all-(4,4) Fano conclusion into this step would be invalid. Only twofold repetition is needed.
- At the mixed quartet, the seven-point intersection of the new anchors C and D uses distinct pivots and disjoint exteriors; the intersections on the old anchors have sizes three and four. For the old anchor B with the four-point triple intersection the available symmetric difference is 7 + 7 − 2·4 = 6, not eight. Taking the other anchor would not suffice.

## 3. Verification boundary

Lean's printed predicates and types for Uniform, Local, Avoids, Hits, Star, RepeatOn, finite_avoidance_witness, pair_ge, small_triple, sevenTracePacking, oppositeStar and finish match the quantifiers above. Each of those checked theorems lists only propext, Classical.choice and Quot.sound. Printed axiom lists alone do **not** discharge theorem parameters. The upper bound still requires its explicit geometric inputs; a successful external replay is separate from Lean's kernel checks. No assertion about all ranks follows.

