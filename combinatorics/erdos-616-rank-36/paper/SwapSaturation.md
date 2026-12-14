# One-point exchange raises the repeated-point bound to eight

Supporting proof note, 2026-12-14. Assume the rank-36 counterexample
geometry in Progress.md and, crucially, the projection cap: companions
at distinct pivots of a minimum pair meet in at most five points on
each shore and have disjoint exteriors. This cap follows from the three
computational exclusions in ../scripts/ and the analytic removal of (7,7)
in PairCap.md. No further computation is used here.

Fix any star of eight companions X_i at distinct pivots. Let W be the set
of points in at least two rows X_i. Every edge meets W in at least seven
points by Progress.md. We show that **every edge meets W in at least
eight points**. Write juxtaposition for set intersection.

Suppose D meets W in a seven-set R. Take F disjoint from R. The traces
DFX_i are mutually disjoint, and for m=|DF| each has size at least
min(8,m−7), by the small-triple bound. Since 8≤m≤36, the inequality
8 min(8,m−7)≤m forces m=8 and all traces singleton. Thus our rows form
a star at D,F as well; in particular W⊆D△F. On each shore the pairwise
row overlaps are at most five. Hence there is d∈R not in all eight rows.
There is also f∈W outside R (indeed, F meets W in at least seven points).

Choose G avoiding the seven points (R∖{d})∪{f}. It contains d: otherwise
the same argument with G in place of F gives W⊆D△G, contrary to f.
Let h<8 be the number of rows containing d and write n=|DG|. Among the
eight traces DGX_i only d can be repeated, so
     
    8 min(8,n−7) ≤ sum_i |DGX_i| ≤ n+h−1 ≤ n+6.

For 8≤n≤36 this forces n=8.

Put t=|DFG|. Because d∈DG∖F, we have t≤7. In the D,F star exactly 8−t
rows have their DF pivot outside G. If each of these rows met DG at
least twice, each would use a point of DG outside F and different from
d, and no such point can be used twice. There are only 7−t available.
Thus some such row Y meets DG once.

At the minimum pair D,Y, both F and G are companions and their singleton
pivots differ, since the DF pivot of Y lies outside G. The projection
cap and disjoint exteriors give |FG∖D|≤5. But G meets W in at least seven
points, of which exactly one lies on D, and W⊆D△F. This requires
|FG∖D|≥6, a contradiction.

Consequently, for any minimum pair A,B and every edge E,

    |AE| + |BE| − 2|ABE| ≥ 8.

For two distinct-pivot companions C,D at A,B, put a=|ACD|, b=|BCD|.
The new inequality at A,C with E=D yields 8+b−a≥8, and at B,C it
yields 8+a−b≥8. Thus a=b: only (4,4) and (5,5) remain.

There is also a direct corollary via Johnson11.md: an eleven-point pair
would force |AC|=|AE|=8, |CE|=11, |ACE|=6 by the spectral argument
there. This violates the improved inequality since 8+11−12=7.
