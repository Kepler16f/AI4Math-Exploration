# R23: Robust equatorial cores and large partial D5 root systems

This is a conditional advance toward the five-dimensional kissing number. It does not exclude every 41-point configuration or improve the unconditional upper bound. All new exclusion results below allow arbitrary real coordinates and need not assume antipodality of the specified pairs unless explicitly stated.

## 1. Main results

A code is a finite subset of the unit sphere in R^5 with mutual inner products at most 1/2. A near-root core means that distinct code points are matched, in a single orthogonal coordinate system, to both oriented unit roots on each retained line, with the stated maximum Euclidean error.

* A near D4 core (24 points) with error <= 1/50 implies total size <= 40.
* A near A4 core (20 points) with error <= 1/208 implies total size <= 40.
* A near A5 core (30 points) with error <= 1/14 implies total size <= 30.
* Of all 15504 choices of 15 of the 20 D5 lines, 9724 satisfy a half-integral polar certificate at radius 1/50. Including the D4 core test gives 9884 choices at radius 1/50. Including the A4 test gives 12524 choices at radius 1/208. The other 2980 choices form eight signed-permutation orbits. They are unresolved by these tests, not counterexamples.
* **Every** choice of 17 D5 lines has a robust completion bound at radius 1/50. This covers all 1140 omitted triples, including the exceptional 40 coherent signed triangles.
* If 17 disjoint designated pairs (u_i,w_i) have ||u_i+w_i|| <= 1/100 and all u_i.u_j are within 1/850 of {-1/2,0,1/2}, then the total code size is at most 40.
* For a hypothetical 41-code containing 17 exact antipodal lines, the unordered mutual quartic loss sum is strictly greater than 3/924800. This is 12000/4913 times the inherited R22 lower bound 17/12800000. The new loss bound is still small and does not force a contradiction with the available upper budgets.

## 2. Equatorial projection lemma

Let E be a four-dimensional subspace. Suppose all points outside a specified core obey ||P_E x||^2 <= R < 3/4. The normal height is nonzero. In either same-sign normal hemisphere write x=(p,h) with h=sqrt(1-||p||^2) in absolute value. A pole excludes every other point on its hemisphere since h>1/2. Otherwise, let a=||p||, b=||q||. The normalized projections of two distinct points have inner product at most

    T(a,b) = (1/2-sqrt(1-a^2)*sqrt(1-b^2))/(a*b).

This is strictly increasing in a and b over 0<a,b<=sqrt(R): the derivative with respect to a has numerator sqrt(1-b^2)/sqrt(1-a^2)-1/2, and positive denominator a^2*b. Hence the projected code in S^3 has upper inner product s=1-1/(2R). In particular it has distinct projected points. If A(4,s)<=m, the original code has at most core_size+2m points.

A near-root core gives |x.r|<=1/2+epsilon for each reference unit root line r, using both matched endpoints. For D4, put v=sqrt(2) P_E x/(1+2epsilon). Then |v_i|+|v_j|<=1. Sort absolute coordinates a>=b>=c>=d>=0. The ordered polar chamber has vertices 0, (1,0,0,0), and the vectors with k entries 1/2 followed by zeros, k=2,3,4. This follows by writing the sorted vector as nonnegative successive differences times initial-segment vectors, with a+b<=1. All vertices have norm squared at most 1. Consequently R=(1+2epsilon)^2/2. With epsilon=1/50, R=338/625 and s=51/676. On S^3, the polynomial f(t)=(t+5/6)^2(t-s) is nonpositive on [-1,s]. Its normalized Gegenbauer coefficients in degrees 0,1,2,3 are 467/1352, 3251/3042, 3227/2704, 1/2, all positive. The strict inequality 9*f0-f(1)=29/24336>0 excludes 9 projected points by the ordinary positive-kernel sum. Hence the total is at most 24+16=40. The exact-core version of this projection idea is known; the explicit perturbation radius is the result used here.

For A4 use the sum-zero hyperplane in R^5, with roots (e_i-e_j)/sqrt(2). The same scaled v has coordinate range at most 1. In a sorted chamber the successive differences are nonnegative with sum at most 1. The vertices are zero and vectors with k coordinates (5-k)/5 and 5-k coordinates -k/5, 1<=k<=4. Their largest squared norm is 6/5. Hence R=(3/5)(1+2epsilon)^2. With epsilon=1/208, R=6615/10816 and s=1207/6615 < 73/400. Section 3 independently certifies A(4,73/400)<=10, giving total <=20+20=40.

For A5 the same sorted chamber in the sum-zero hyperplane of R^6 has maximum squared norm k(6-k)/6=3/2. This hyperplane is already the full five-dimensional ambient space. Thus every extra point must have norm squared <=(3/4)(1+2epsilon)^2. At epsilon=1/14 this is 48/49<1, impossible. This proves the stated maximality of the near A5 core, without projecting to a cap.

## 3. Exact expanded Petersen certificate

We use the symmetrized monomials m_ijk, the average over the six permutations of the three variables. The polynomial below is the gamma=1/2 member of the family in Bachoc--Vallentin, Optimality and uniqueness of the (4,10,1/6) spherical code, JCTA 116 (2009), 195--204, arXiv:0708.3947, Eq. (34). The contribution here is an explicit positive semidefinite representation with verified rational matrices and a positive-margin certificate on the expanded cube.

    F = 11664*m320 + 17496*m221 + 5832*m220 - 13608*m211
        + 1296*m210 - 378*m111 - 648*m110 + 396*m100 - 50.

Let F0, F1, F2 be respectively

    [[850,0,-2250,0], [0,1044,0,0], [-2250,0,9054,-972], [0,0,-972,17496]]
    [[396,-648,0], [-648,5022,-6804], [0,-6804,17496]]
    1800.

Set f0=575/2. Exact principal minors establish F0-f0 E00 >= 0, F1 >= 0, F2>0. The first matrix is singular, so nonnegative principal minors rather than a strict Sylvester test are used.

For completeness, the kernel positivity does not require a numerical SDP solver. For three unit vectors a,b,c in R^4, write x=a.b, y=a.c, z=b.c. Anchor at a. For k=0 use the products x^i y^j. For k=1 use x^i y^j(z-xy), which are Gram products of the tangent projections multiplied by x^i and y^j. For k=2 use the scalar (3(z-xy)^2-(1-x^2)(1-y^2))/2. This is 3/2 times the inner product of the traceless rank-one tangent tensors in the three-dimensional tangent space. Summing over b,c for fixed a gives positive semidefinite matrices (or a nonnegative scalar). Summing over a and symmetrizing preserves positivity. Therefore for any finite S^3 code of N points, the sum of F over all ordered triples is at least f0*N^3. The program expands this representation and independently matches the displayed polynomial exactly.

The new certified bounds are

    F(1,1,1)=22000,
    F(t,t,1)<=285 for -1<=t<=73/400,
    F(x,y,z)<=46 for (x,y,z) in [-1,73/400]^3.

The last inequality is on the whole cube, even without the Gram determinant constraint. It is certified by exact tensor Bernstein subdivision; both polynomials (46-F and 285-F(t,t,1)) have strictly positive minimum coefficients on every final leaf. For the cube: 157 nodes, 79 leaves, maximum depth 14. For the pair: 3 nodes, 2 leaves. A second pass reconstructs every actual rational leaf box and recomputes its coefficients by direct expansion, rather than propagating de Casteljau coefficients. Both cover trees are stored in verification.json and regenerated from scratch.

For N=11, separate triples with all equal, exactly two equal, and all distinct. Dividing the upper/lower total bounds by N yields the necessary inequality

    (575/2)*121 <= 22000 + 30*285 + 90*46.

The left exceeds the right by 195/2. Hence any S^3 code with all distinct inner products <=73/400 has at most 10 points, since larger codes contain an 11-subset.

Audit note: directly transcribing Eq. (25) of the accessible Bachoc--Vallentin preprint and subtracting the stated f0 E00 produced a negative determinant in our check. Also its printed factor in Eq. (28) did not agree with expansion of Eq. (27). We do not draw a conclusion about the published theorem from these transcription-level discrepancies. We instead use the gamma=1/2 polynomial and explicitly verify all matrices, the kernel identity, and the inequalities needed for this new bound. The exact Petersen optimality/uniqueness theorem itself is a known result and is not claimed as new. The new robust A4 exclusion is self-contained given the elementary positive-kernel argument above.

Optional equality consequence, using the published Petersen uniqueness theorem: an exact A4 core in a 40-code has 10 points on each normal hemisphere. Their projected directions must be the Petersen code, in which every vertex has a neighbor with inner product 1/6. Strict monotonicity in Section 2 forces every projection to attain squared radius 3/5. The projection is thus one of the 20 signed vectors +/- (1_S-(2/5)1)/sqrt(2) with |S|=2. On one cap, opposite-sign labels with disjoint subsets conflict (inner product 4/5), and the within-sign label sets are compatible. In the bipartite disjointness graph of the ten 2-subsets, every nonempty proper subset on either side has strictly more neighbors than its size, as checked over all 1022 subsets (also follows from connected regular bipartite graph). A 10-set must therefore choose all positive labels or all negative labels. Cross-cap pairs are automatically compatible since their inner products are <=3/5-2/5=1/5. The relative sign choice gives exactly D5 or Q5 up to isometry, which agrees with the known constructions of Cohn--Rajagopal. This equality classification uses the published uniqueness result; no such external result is needed for the new upper bounds.

## 4. Half-integral polar certificates for partial D5

Index the 20 unnormalized D5 lines by (i,j,sigma) for 0<=i<j<5 and sigma=-1,+1, in lexicographic order (line representative r=e_i+sigma e_j). Let T denote the omitted five lines, and P_T={v: |r.v|<=1 for r not in T}. Any extra point outside the specified 30 near-root endpoints has scaled v=sqrt(2)x/(1+2epsilon) in P_T.

The full root-line frame is 8I. The frame operator of the five omitted lines has norm at most 6 by the Gram row-sum bound (diagonal 2, other absolute entries <=1). The retained frame is at least 2I. Thus P_T is bounded and ||v||^2<=15/2.

Every vertex of P_T is half-integral. Indeed choose five independent active equations v_i+sigma v_j=+/-1. Regard them as signed edges on the five coordinates (parallel edges allowed). In a connected component every variable is plus or minus a chosen initial variable plus an integer. Since the equations have full rank, every component must have a cycle that reverses the coefficient of the initial variable: otherwise that component retains a free real parameter. The reversing cycle forces twice the initial variable to be an integer. Thus all 2v_i are integers. The norm bound shows |2v_i|<=5 and sum (2v_i)^2<=30.

We call T certified by the polar test if no point k/2 with k in this finite integer box is feasible in P_T and has squared norm >=2 except an unnormalized D5 root of squared norm exactly 2. To verify this property, enumerate all 11^5 integer tuples k. Discard sum k_i^2<8, sum k_i^2>30, and actual roots at equality. For each remaining tuple calculate the bad mask M(k)={lines |k_i+sigma k_j|>2}. Only masks of size <=5 matter. A tuple is feasible exactly when M(k) is a subset of T. There are 1440 relevant tuples and 520 distinct masks. Mark all their five-element supersets unsafe. This leaves exactly 9724 safe templates. Independently enumerate sorted absolute-value tuples, all signed permutations, and submasks of each five-set; both results agree. This test intentionally may reject a template even if it could be treated by another method.

For a safe T every vertex has norm squared <=2; the only ones attaining 2 are missing directed D5 roots. Every other vertex has squared norm <=7/4 by half-integrality. For epsilon=1/50, put D=2-2/(1+2epsilon)^2<1/4. Write a physical scaled point as a convex combination v=sum lambda_j v_j of vertices. The exact variance identity

    D = sum lambda_j (2-||v_j||^2) + sum lambda_j ||v-v_j||^2

implies that total weight on the norm-squared-two vertices is at least 1-4D. Hence at least one missing directed root r satisfies ||v-r||^2<=D/(1-4D). In unit coordinates,

    ||x-r/sqrt(2)|| <= (1+2epsilon)*sqrt(D/(2*(1-4D)))+2epsilon < 1/2.

The squared comparison after subtracting 2epsilon has exact margin 967/167500. Two code points within distance strictly less than 1/2 of the same unit root have mutual distance <1 and therefore inner product >1/2, forbidden. There are just ten missing directed roots, so at most ten extra points. In the exact case D=0 every extra is one of the missing roots itself.

A D4 subsystem on four of the five coordinates requires all its twelve lines, and an A4 subsystem is given by one line e_i-s_i s_j e_j per coordinate pair for a fixed sign vector s (16 choices modulo common sign). These supply the extra certified templates reported in Section 1. Enumeration of all signed coordinate permutations gives 33 orbits of the five-deletion sets; eight are not certified by the union of the three methods. The complete orbit table is in polar_verification.json.

## 5. Universal 17-line bound at radius 1/50

Among 1140 omitted triples T, 1100 can be enlarged to a five-set certified at radius 1/50 (safe polar test or containing D4). Discard the two additional retained line pairs from the specified core, not from the code, and apply Section 4 or Section 2. The exact enumeration identifies the remaining 40 triples: choose three coordinates and coherently choose their signs, modulo simultaneous reversal, then omit the three corresponding pair-sum lines. There are 10*4=40 such choices. It suffices to treat the missing lines e1+e2,e1+e3,e2+e3. Sign changes and permutations reduce all 40 to this case.

Set epsilon=1/50, v=sqrt(2)x/(1+2epsilon), ||v||^2=M=625/338. All retained constraints |v_i+/-v_j|<=1 hold. If every absolute-coordinate pair sum were <=1, sorted coordinates give ||v||^2<=5/4 (if largest a<=1/2, use 5a^2; otherwise use a^2+4(1-a)^2 and convexity on [1/2,1]). This contradicts M. Thus the two largest absolute coordinates give a missing directed root label. In this triangle template these two coordinates are among the first three, and have matching signs. Ties may be resolved arbitrarily. For two points with the same label we may make their first two coordinates positive and their label the pair (1,2). Denote the larger and smaller of those coordinates by a,b. The other two outside the triangle have absolute values at most 1-a, by the retained constraints; also a<=1. The third triangle coordinate has absolute value <=b.

First show a+b>3/2. If a<=1/2 then ||v||^2<=5/4. Otherwise assuming a+b<=3/2 gives b<=min(a,3/2-a) and

    ||v||^2 <= a^2+2b^2+2(1-a)^2.

On [1/2,3/4] bound b<=a; on [3/4,1] bound b<=3/2-a. The two convex quadratics have endpoint maxima <=29/16<M. Thus a+b>3/2 and a>3/4. The same holds for a second point a',b'.

If the third triangle coordinates of the two points have nonnegative product, discard their contribution. The first two coordinates contribute at least a*b'+b*a' by rearrangement. The last two contribute at least -2(1-a)(1-a'). Using b>3/2-a and b'>3/2-a' therefore gives a strict lower bound by

    (7/2)(a+a')-4aa'-2.

This bilinear function has minimum 1 on the rectangle [3/4,1]^2 by checking its four corners. Consequently v.v'>1.

If the third coordinates have opposite signs, one point has a negative third coordinate relative to the positive label. For that point all three remaining absolute coordinates are <=1-a: the difference line to the negative third coordinate is retained. Hence ||v||^2<=2a^2+3(1-a)^2. The bound a<=9/10 is impossible by convex endpoint evaluation on [1/2,9/10] (and the easy a<=1/2 case). Also b^2>=M-a^2-3(1-a)^2>=M-1>81/100, so a,b>9/10. Its three remaining absolute coordinates are <1/10. For the other point the sum of the remaining three absolute coordinates is at most 1+2(1-a')<3/2. Thus the dot product is strictly greater than (9/10)*(3/2)-(1/10)*(3/2)=6/5>1.

Both cases imply the original unit-vector dot product exceeds 1/2. Each of the six directed labels can therefore hold at most one extra point. The total is at most 34+6=40. This closes all 1140 templates. Notice that no assumption on the structure of the remaining points was used.

## 6. Improved local-order integer rounding and near antipodes

This extends the R22 common Gram-template bridge. Given n=15 or n=17 unit representatives u_i in R^5, write G=U^T U, round off-diagonal entries to K={-1/2,0,1/2} to form G0, and let E=G-G0. Assume each rounding error is <=eta=1/850. Put B=2G0 (integer diagonal 2). For a k-by-k principal submatrix, the perturbation from 2G has operator norm <=d_k=2(k-1)eta, using the *local* row count. Its eigenvalues are >=-d_k, and their absolute sum <=2k(1+d_k). For k<=5 a negative principal determinant has absolute value at most

    d_k*(2k(1+d_k)/(k-1))^(k-1).

For k>=6, rank(2G)<=5 and Weyl give at least k-5 eigenvalues of absolute value <=d_k. The determinant has absolute value at most

    d_k^(k-5)*(2k(1+d_k)/5)^5.

For every 2<=k<=17 both appropriate bounds are <1, checked exactly. The largest is 1170572956434432/1178592236328125<1. Integer principal minors thus are nonnegative and those of order >=6 vanish. Hence B is positive semidefinite of rank <=5. This avoids the earlier use of the full n-row perturbation in every small minor.

Using the standard ADE classification (the only root-system classification input), the integer Gram of vectors of squared length 2 with integral mutual dot products generates an equal-length crystallographic root system. To see this, choose a real basis from the vectors: all their coordinates in this basis are rational with bounded denominators by the integer Gram linear equations. Their integer span is a discrete integral lattice. The squared-norm-2 shell is a finite root system closed under root reflections. The n distinct lines are among its roots. In rank <=5 the largest systems are D5 (20 lines), A5 (15 lines), D4+A1 (13 lines); hence n=17 forces D5, and n=15 forces A5 or D5. Normalizing the roots gives a common V with V^T V=G0.

Alignment: if VV^T>=lambda I, put X=UV^T(VV^T)^-1. Direct multiplication gives X^T X-I=(VV^T)^-1 V E V^T(VV^T)^-1, with norm at most d=||E||op/lambda. Polar decomposition X=OT gives ||T-I||<=d/(1+sqrt(1-d)). From X^T u_i-v_i=(VV^T)^-1 V E e_i, obtain

    ||O^T u_i-v_i|| <= ||E e_i||/sqrt(lambda) + d/(1+sqrt(1-d)).

For 17 D5 lines the retained frame is >=2I (full unit frame 4I; removed three have Gram row norm <=2). With eta=1/850, d<=8eta and ||E e_i||<=4eta, the alignment error is <(3+800/199)eta =1397/169150. If the original pairs have ||u_i+w_i||<=1/100, the error of the opposite endpoints is <6177/338300<1/50. Section 5 excludes 41 points. All choices of 17 retained roots are covered, and exact antipodal pairs are not required.

For 15 rounded lines the retained frame is >=I for D5 and 3I for A5. The alignment bound is <(15/4+1400/199)eta. At eta=1/850, adding pair error 1/150 is still <1/50. Thus the wide 9884 D5 templates and A5 are excluded under those conditions. At eta=1/2400 and pair error 1/4000, the alignment error plus pair error is <1/208, covering the union of 12524 D5 templates as well as A5. In all cases template type is determined from the *common* rounded Gram, not independent local matches.

Total-error version for 17 exact antipodal lines: if sum_{i<j} dist(g_ij,K)^2<=1/57800, then f=||E||F<=1/170. The same determinant proof with d_k replaced by 1/85 works for all k (also explicitly checked). Since E is symmetric with zero diagonal, ||E e_i||<=f/sqrt(2). With lambda=2, the alignment bound is <=(1/2+50/199)f <1/50. Hence any 41-code with 17 exact antipodal lines must have a strictly larger sum of squared deviations. For |t|<=1/2, let h(t)=t^4-t^2/4. The elementary scalar inequality -h(t)>=(3/16)dist(t,K)^2 holds: for |t|<=1/4 use t^2(1/4-t^2); for |t|>=1/4 put e=1/2-|t|<=1/4 and bound -h>=3e/64>=3e^2/16. Consequently the unordered total mutual loss is >3/924800. This is a stronger necessary condition but not a complete loss-budget contradiction.

## 7. Scope, verification and literature

Run in order:

    python verify_r23.py
    python verify_polar.py
    python verify_bridge.py

The first needs SymPy; the other two use only the Python standard library. Each produces an exact JSON certificate summary. The first includes tensor Bernstein subdivision and direct reexpansion on all leaves; the second includes independent signed-permutation and submask checks; the third checks all arithmetic and the complete exceptional triple classification. The analytic reductions in this report are needed in addition to the finite checks. No random samples or floating solver results enter these proofs. Exploratory floating optimization was used to find a useful expanded Petersen threshold and inspect the coherent triangle case, but the final inequalities have exact proofs. No dispatchable subagents were available, no Lean formalization or outside peer review was performed, and no external repository was modified. We have not replayed the entire older R1--R22 chain. The present bounds have self-contained analytic proofs except standard root-system classification for the rounding bridge, the ordinary spherical harmonic positive-kernel facts, and the explicitly labeled optional equality result using the published Petersen theorem.

References (prior work, not claims of priority):
- C. Bachoc and F. Vallentin, Optimality and uniqueness of the (4,10,1/6) spherical code, J. Combin. Theory A 116 (2009), 195--204, doi:10.1016/j.jcta.2008.05.001, arXiv:0708.3947. The polynomial family is theirs; the expanded-cube verification and application to robust partial cores are the contributions here.
- H. Cohn and I. Rajagopal, Variations on Five-Dimensional Sphere Packings, Discrete Comput. Geom. (2026), doi:10.1007/s00454-026-00841-x. The A4/D4 layer constructions and multiple nonisometric 40-codes are known. The exact D4 projection bound also occurs in the public wustep/maths attack record; we do not claim priority on that case.
- T. S. Tomar, The kissing numbers in dimensions five, six and seven are at most 43, 76 and 132, 2026 preprint, https://www.mefyi.com/papers/kissing-numbers-five-seven/. The reported upper bound 43 is not independently verified in this round.

Remaining bottleneck: force arbitrary 41-codes to contain one of these cores. In particular we have not shown that every hypothetical 17-pair code satisfies the new rounding or near-root conditions; the eight unresolved 15-line deletion orbits are specific residual geometric tasks, not the entire general problem. No proof of tau_5=40 or unrestricted improvement is asserted. A full originality search is still needed before publication.
