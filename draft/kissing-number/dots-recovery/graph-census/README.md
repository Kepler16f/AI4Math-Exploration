# Reconstructed residual graph census (2026-12-15)

Independently rebuilt the combinatorial input to the earlier Dots 17-pair and 16-pair branches. This is a graph classification, **not** a certificate of geometric infeasibility.

For a hypothetical 41-point spherical code in R^5, choose one maximizing the number r of exact antipodal pairs (or use the fixed edge-budget maximization in R16). An antipodal pair is an isolated edge in the deep graph, whose edges are precisely scalar products < -1/2. The residual deep graph is triangle-free: the squared norm of the sum of three mutually deep vectors would be negative.

If a nonempty independent residual set I has 0<|N(I)|<=|I|, delete its neighborhood and add the antipodes of |N(I)| members of I. All added vectors are compatible with retained points, and pairwise compatible with each other. This preserves cardinality and increases r. If I has empty neighborhood, a residual isolate can be paired by removing one endpoint of any other residual deep edge; if no such edge exists, representatives of the r pairs and all residual points give at least 21 mutually safe lines for r<=18, impossible by the R16 quartic positive-kernel argument. Thus every nonempty independent set strictly expands. This condition pertains to a maximal-pair representative, not all fixed-r codes unless stronger exclusions are assumed.

To enumerate all triangle-free graphs on n vertices, start with the empty graph and add each new vertex with each independent set of existing vertices as its neighborhood, including the empty set. Every triangle-free graph arises by this procedure. Deduplicate only with exact graph isomorphism; degree and WL invariants only bucket candidates. Finally test all nonempty independent subsets for strict expansion.

Fresh execution with NetworkX 3.6.1 gave total triangle-free unlabeled counts for n=1,...,9: 1,2,3,7,14,38,107,410,1897.

- Order 7: 6 strictly expanding types; counts by edge count 7:1, 8:2, 9:2, 10:1. The unique 7-edge class is C7.
- Order 9: 170 types; counts 9:1, 10:5, 11:21, 12:43, 13:49, 14:31, 15:14, 16:4, 17:2.
- These counts recover the previously reported 6 and 170 candidate totals. Original Dots class identifiers were not available, so no original ID correspondence is claimed. The reported 54 contact-arrangement interval proof for C7 and 87 geometric exclusions among the 170 classes remain separate outstanding recovery tasks. Do not equate this census with those exclusions.

Replay: install NetworkX 3.6.1, then run `python census.py` and `python verify_census.py` with assertions enabled. The first regenerates order-9 JSON and the second checks exact correspondence of both compact graph6 lists.
