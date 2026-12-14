# Local elimination (4,5) by saturation transfer

Alternate certificate, dependent on the earlier local checker, [PairCap.md](../paper/PairCap.md) (distinct pairs meet in 8..11), and the repeated-point lemma of [Progress.md](../paper/Progress.md). See the primary replay instructions in the [project README](../README.md); this note documents the optional cap-11 route. Prior exclusions remove (5,6); all larger types are already ruled out by paircap=11.

Let X,Y meet in eight and let R be any label whose intersection L with the symmetric difference of X,Y has size seven. Call R a saturated donor. Choose arbitrary companions E_i of X,Y for all eight pivots, one at each pivot, including any one or two prescribed at distinct pivots. Write W for the set of points used by at least two of these companions. By minimum-star geometry W is contained in the symmetric difference of X,Y. Thus any G missing L has the eight traces R∩G∩E_i pairwise disjoint. At least one such G exists by avoidance. As in [Progress.md](../paper/Progress.md), with m=|R∩G| every trace has size at least min(8,m−7). Consequently m≥8 min(8,m−7), where 8≤m≤36, forcing m=8 and all eight traces singleton. In particular the E_i are also companions with distinct pivots of R,G. These implications hold for every such G, whether or not specified in the computation.

The additional tests compared with local36.cpp are:
* satfour: given X,Y,R as above, every companion E has |RE|=8 and every G missing L has |RG|=8.
* satfive: two companions J,K at different pivots of X,Y have |RJK| and |JK|−|RJK| in {4,5}, since these are the projected overlaps of J,K at R,G. Also when J misses L and K is any companion, |JK|=8 and |RJK|=1, and symmetrically when K misses L.
* In the joint intersection array z the tests for saturation, avoiding L, and being a companion are respectively z[x+r]+z[y+r]−2z[x+y+r]=7, z[x+r+j]+z[y+r+j]−2z[x+y+r+j]=0, and z[x+y+k]=1. Label positions are powers of two. In Node::possible, zz copies old joint intersections into the lower half and the proposed label's joint intersections into the upper half. No cell indexing exceeds 511. Neither test assumes all labels distinct.
* The rest of the certificate algorithm is unchanged. 63 nodes suffice for (4,5). The first printed request is not the refuted request: index 1, zero based, is refuted.

This result alone does not remove (5,5).
