# Analytic pivot reversal: exclusion of a pair of size eleven

Supporting note. We use the minimum-pair geometry (8 is the minimum size, all prescribed thin traces on pairs are realized), the symmetric-difference bound at minimum pairs, the empty-quartet bound of 38 repetitions, and the projection bound 5 (hence total companion cap 10) from PairCap.md. **No Johnson amplification, six-trace computer search, or seven-row certificate is required.**

Suppose C,D intersect in eleven points. Choose F meeting that intersection in exactly four points, so |CF|=|DF|=8. Here and below concatenation denotes intersection. Choose four companions E_i at the minimum pair C,F, one through each of the four points of (CF)∖D. Write |DE_i|=8+h_i.

1. **Common D support.** In the empty quartet C,D,F,E_i the first three use 11+8+8−4=23 repetitions, and E_i uses 15 more on C∪F. Thus E_i meets D only on
   M=((CD)∖F) ∪ ((DF)∖C), a set of 7+4=11 points.
   If h_i=0, then for any j≠i we have |DE_iE_j|≥5+h_j, whereas the symmetric-difference inequality at D,E_i requires
   |E_iE_j|≥2|DE_iE_j|+7−(8+h_j)≥9+h_j.
   Thus h_j≤1, and |DE_iE_j|=5+h_j (one more would exceed the cap 10). Hence the two omitted sets in M are disjoint.

2. **Reverse the pivot.** Fix i, put E=E_i, h=h_i and q=|CDE|≤7. Now F is itself a companion at C,E, with its pivot outside D. If q≤6, take a second companion G at C,E with a different pivot outside D. For each H=F,G the quartet C,D,E,H has empty intersection; the first three cost 11+8+(8+h)−q repetitions, and H uses 15 on C∪E. Therefore H meets D outside C∪E in at most q−4−h points. Inside C∪E it can use only ((CD)∖E) ∪ ((DE)∖C), of size 19+h−2q. It follows that
   |D∩(F∪G)|≤19+h−2q+2(q−4−h)=11−h.
   Put |DG|=8+k. Then |DFG|≥5+h+k. Applying the symmetric-difference bound at D,F gives
   |FG|≥2|DFG|+7−(8+k)≥9+2h+k.
   Since F,G are companions at different pivots, |FG|≤10. In particular h=0.

3. **Finish.** Thus any positive h_i forces |CDE_i|=7, and then the symmetric-difference bound at C,E_i with donor D gives 11+(8+h_i)−14≥7, i.e. h_i≥2. Two positive h_i are impossible because both E_i would contain all seven points of (CD)∖F, contradicting their C-shore overlap cap of five. So at least one h_i vanishes. Part 1 now forces every h_i≤1 and hence all h_i=0. But their four omitted triples in M would be pairwise disjoint in eleven points, a contradiction.

This proves that all pairs in the edge-critical candidate have size at most 10, conditional on the cited prior reductions.

## Optional shortcut covering 12 and 13

The same reversal proves all three exclusions at once once the companion cap 10 is available. Suppose |CD|=8+p, 3≤p≤5, and F is a thin witness of trace size 1+p. Choose 7−p≥2 off-D companions at C,F. Some E among them has q=|CDE|≤6, because otherwise two companions would contain all seven points of (CD)∖F in their C-projections. As above F,G are then two off-D companions at C,E. With |DE|=8+h and |DG|=8+k, the common available inside support in D has size 16+p+h−2q, and each exterior contribution is at most q−1−p−h. Hence |D∩(F∪G)|≤14−p−h, whence |FG|≥3+2p+2h+k by symmetric difference at D,F. This immediately rules out p≥4, and p=3 is the argument above.
