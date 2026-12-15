# R15: component energy budgets and independent-set trades in the five-dimensional kissing problem

Date: 2026-12-14. Target: the five-dimensional kissing number, not dimension 15. This report supplies self-contained proofs of the main component/trade results, a self-contained rederivation of the earlier 37/144 C5 upper bound, an adaptive reflection certificate (using the R14 reflection theorem for its comparison form), and exact rational examples. It does not prove tau_5=40 or improve an unconditional integer bound.

## 1. The component capacity principle

Let C be any finite kissing code in R^5, i.e. unit vectors with different-point inner products at most 1/2. Put h(t)=t^4-t^2/4. The standard normalized dimension-five Gegenbauer polynomials satisfy

    P2(t)=(5t^2-1)/4,
    P4(t)=(21t^4-14t^2+1)/8,
    h(t)=1/28+P2(t)/3+8P4(t)/21.

The spherical harmonic addition theorem makes the two nonconstant kernels PSD. In particular for every nonnegative probability weighting a, its energy E=a^T h[G] a is at least 1/28. Let the *deep graph* have an edge exactly when g_ij < -1/2. Any pair from distinct deep components has |g_ij|<=1/2, so h(g_ij)<=0.

For any partition into groups with no deep edges between groups, let e_j be the energy of any probability weighting on group j (possibly with zero weights), and define c_j=1/e_j, T=sum c_j. Give group j total mass c_j/T. The within-group energy is exactly 1/T, and cross-group energy is nonpositive. Thus

    sum_j 1/e_j <= 28.                                  (1)

In particular, the same holds for e_j=mu(G_j), the minimum nonnegative weighted energy of that group. These minima exist by compactness and are at least 1/28. An independent set of size m inside a group gives e_j<=3/(4m), since h(1)=3/4 and all distinct entries have nonpositive h. A deep component consisting of a single pair x,y, with t=x.y, has exactly

    mu_pair = (3/4+h(t))/2 = 3/4-D/2,
    D=3/4-h(t)=(1-t^2)(t^2+3/4).

Indeed the two-point energy is 3/4-2a(1-a)D, minimized at a=1/2, with the exact antipode equality case also allowed. The excess reciprocal energy above 4/3 is

    1/mu_pair - 4/3 = 8D/(9-6D).                         (2)

Equation (1) is an optimized regrouping of the ordinary positive-kernel argument, not a claim to have invented spherical harmonic positivity.

## 2. Two elementary global graph constraints

A deep triangle would make the squared norm of the sum of its three unit vectors strictly negative. Hence the deep graph is triangle-free. Its independence number in R^5 is at most 20. To see this, 21 independent vertices would have absolute inner products at most 1/2. Their uniform h-energy is at most (3/4)/21=1/28. Equality in the harmonic bound then forces all distinct squared inner products to be 0 or 1/4, and forces their frame operator to be (21/5)I. For any one vertex the frame identity would give 1+k/4=21/5 for an integer k, which is impossible since 4(21/5-1)=64/5. Any larger independent set contains a 21-subset.

In particular, if a 41-point candidate has 18 isolated deep edges (components K2, not necessarily antipodal), its remaining five vertices have independence number at most 2. A triangle-free graph on five vertices with independence number at most 2 is C5: every neighborhood is independent, so each degree is at most 2; a degree at most 1 leaves at least three nonneighbors, among which some two are nonadjacent, contradicting the independence bound. All five degrees must be 2. This is also checked over all 1024 labeled graphs in the verifier.

## 3. Self-contained rederivation of the earlier five-cycle bound

We use the R4 bound mu_C5 <= 37/144. For independence from the old archive, here is a complete short proof of the exact bound.

Label the strict deep cycle in cyclic order. Let alpha_i=arccos(-g_{i,i+1}), indices modulo 5. Every alpha_i lies strictly between 0 and pi/3: an exact antipode would contradict the adjacent deep edge and a shallow chord. The angular triangle inequality, using sign flips at alternate steps, gives alpha_i+alpha_{i+1}>=pi/3 and sum alpha_i>=pi (the five-step signed path connects a vector to its negative).

**Shortening lemma.** There are beta_i<=alpha_i with adjacent sums >=pi/3 and total pi. Rescale by pi/3 and minimize the total of the five coordinates under upper bounds alpha_i/(pi/3) and adjacent sums >=1. All coordinates are positive because every upper bound is strictly less than 1. At a minimizer every vertex is incident to a tight edge; otherwise decrease its coordinate. The tight-edge subgraph is the whole cycle, a path on five vertices, or disjoint paths on three and two vertices. Along any path the entries alternate x,1-x. The totals in these three possibilities are respectively 5/2, 2+x (up to reversal), or 2+x (with x in (0,1)). Thus the minimum is less than 3. Interpolate with the original vector, whose sum is at least 3, to obtain total 3. In the original units all beta_i are strictly between 0 and pi/3.

**Planar comparison and positive quadrature.** Set theta_0=0 and theta_i=sum_{j<i}beta_j. The planar unit vectors (-1)^i(cos theta_i,sin theta_i) have deep entries -cos beta_i and shallow entries cos(beta_i+beta_{i+1}); these satisfy the required kissing bound. The five distinct projective angles theta_i modulo pi have nonnegative quadrature weights exact for 1,cos2theta,sin2theta,cos4theta,sin4theta. We prove this assertion rather than assuming it. Use the cardinal functions

    L_i(theta)= product_{j != i} sin(theta-theta_j)/sin(theta_i-theta_j).

They belong to the five-dimensional trigonometric space above and are cardinal at the nodes. A member of that space vanishing at five distinct projective angles is identically zero (multiply by exp(4i theta) and use the degree-four polynomial in exp(2i theta)). Thus a_i=integral_0^pi L_i(theta)dtheta/pi is exact for that space. To verify its sign, rotate node i to 0 and order the other four angles in (0,pi). The denominator is positive. Write x,y,z for the three successive gaps among those four angles. Their sum is at most 2pi/3 by the adjacent gap constraint at the removed node; individually each is at most pi/3. The numerator integral, times 8, equals

    cos(x+2y+z)+cos(x+z)+cos(x-z).

Put u=x+z. For u<=pi/3, the expression is at least 2cos u+cos(u+2pi/3)>=0, by monotonicity of cosine on [0,pi]. For u>=pi/3, we have y<=2pi/3-u and |x-z|<=2pi/3-u. The expression is at least cos u+cos(4pi/3-u)+cos(2pi/3-u)=0. In this physical strict cycle all individual gaps are strictly smaller than pi/3, so the relevant bound is strict (in the first case y<pi/3; in the second case |x-z|<2pi/3-u). Therefore every a_i>0. The constant moment gives sum a_i=1. Applying exactness to |1+exp(2i(theta-theta_i))+exp(4i(theta-theta_i))|^2, whose integral average is 3 and value at node i is 9, proves a_i<=1/3.

The planar h-energy for these weights equals 1/4, since

    h(cos theta)=1/4+(3/8)cos(2theta)+(1/8)cos(4theta)

and both nonconstant weighted moments vanish. The physical deep entries have no larger h than the planar entries: beta_i<=alpha_i and h is increasing with |t| on [1/2,1]. For shallow entries h lies in [-1/64,0] because h(t)=(t^2-1/8)^2-1/64. Thus the physical energy at these weights is at most 1/4+(1/32) sum_{shallow edges} a_i a_j.

**Capped-cycle inequality.** The shallow graph is another C5. If x_i=3a_i in [0,1] and sum x_i=3, then sum_{edges} x_i x_j<=2. At a maximizing point with the fewest fractional coordinates, any two nonadjacent fractional coordinates could exchange mass until one hits a boundary: the objective along this segment is linear, so a nondecreasing endpoint exists. Hence fractional coordinates form a clique of size at most two. If all coordinates are integral, exactly three are 1 and triangle-freeness gives at most two edges. Otherwise the adjacent fractional pair sums to 1, and the other three coordinates consist of two 1s and one 0. The three cases (up to rotating the fractional pair to {0,1}) are polynomials 2-t^2, 2-(1-t)^2, or 1+t(1-t), all at most 2 on [0,1]. The verifier checks these finite cases directly. Consequently

    mu_C5 <= 1/4+(1/32)*(2/9) = 37/144.                   (3)

This is a rederivation of the prior bound, not a new improvement of its value. For a planar physical C5 the same quadrature, together with the nonnegative planar harmonic terms, proves mu_C5=1/4.

## 4. New global component classification and trade budget

Suppose a hypothetical 41-point code has k deep components isomorphic to C5, with the remaining graph bipartite. More generally the following argument only needs an independent set of size ceil((41-5k)/2) in the remainder. By (1) and (3),

    (4/3)ceil((41-5k)/2) + (144/37)k <=28.                (4)

For k=0 the independence obstruction gives impossibility. For k>=2 the left side is at least 82/3+(62/111)k>28. Thus k=1. The remaining 36 vertices must have independence number exactly 18, since a set of 19 would give 76/3+144/37>28. In the bipartite case each connected component is balanced: otherwise choosing its larger side and larger sides of the others gives an independent set of size >18. Each component has independence number exactly half its size, hence a perfect matching by Konig's matching theorem. None of this assumes the existence of even one exact antipodal pair.

Here is a stronger constraint for *any* isolated C5 and an independent 18-set in the remaining graph, whether the remaining graph is bipartite or not. Let phi be a real Hilbert-space feature map for h (a Gram factorization suffices on the finite code), so <phi(x),phi(y)>=h(x.y). For any distribution on independent 18-subsets S of the other 36 vertices define

    F(S)=sum_{x in S} phi(x),
    L(S)=sum_{unordered distinct x,y in S} -h(x.y) >=0,
    B=E||F(S)-E F(S)||^2 + 2 E L(S).

Its average probability weighting on those 36 vertices has energy

    E_R=||E F(S)||^2/324 = (27/2-B)/324.

This follows from ||F(S)||^2=27/2-2L(S) and the Hilbert-space variance identity. The component principle applied to this average and the isolated C5 gives the exact necessary inequality

    324/(27/2-B) + 1/mu_C5 <=28.                          (5)

The denominator is positive by harmonic positivity. Substituting (3) yields

    B <= 27/2 - 324*(37/892) = 27/446.                   (6)

This constraint retains the common-source h-feature sums and does not rely on exact antipodality. In particular, for any two independent 18-sets S,T in the remainder, take their equiprobable distribution. Then

    ||F(S)-F(T)||^2/4 + L(S)+L(T) <=27/446,
    ||F(S)-F(T)||^2 <=54/223.

If they differ by only one replacement x -> y, then ||phi(x)-phi(y)||^2=2D(x.y). Thus D<=27/223. The exchanged vertices must be deep neighbors, since otherwise their union is independent of size 19. The exact rational evaluation D(963/1000)>27/223 shows

    x.y < -963/1000.                                    (7)

This applies even when the exchanged vertices belong to a larger connected component, rather than to an isolated pair. The exact constant is a sufficient rational threshold, not an optimized decimal endpoint.

For the balanced bipartite case, independently choose one of the two color classes of each component with probability 1/2. All choices are independent 18-sets. If F_A,F_B are the feature sums of a component's two color classes, variance is exactly sum ||F_A-F_B||^2/4 by independence. Equation (6) controls both this variance and the nonnegative cross penalties. Consequently the squared differences of all component color-class feature sums add to at most 54/223. This is a constraint on fourth-order features, not just on counts or scalar inner-product histograms.

## 5. Quantitative consequences for 18 isolated deep pairs

For 18 isolated K2 components and the C5 component, let t_i denote each pair's inner product and D_i=3/4-h(t_i). From (1), (2), and (3),

    sum_i 8D_i/(9-6D_i) <= 4-1/mu_C5 <=4/37.              (8)

Each individual D_i<=9/80 by solving the scalar inequality, so |t_i|>193/200 (the verifier evaluates D(193/200)>9/80). Choosing one endpoint independently in each pair gives variance sum D_i/2, hence (6) yields sum D_i<=27/223. Equivalently the same bound follows by convexity of 8D/(9-6D) in (8). The identity D_i=(1-|t_i|)(1+|t_i|)(t_i^2+3/4) and the previous individual threshold imply

    sum_i ||x_i+y_i||^2 < (2*(27/223))/[(393/200)*(42/25)] <3/40.

Direct rational evaluation of (8) also gives:

- at least 17 pairs have t_i<-0.98;
- at least 15 pairs have t_i<-0.99;
- at least one pair has t_i<-0.998.

All boundaries are included in the arithmetic (an offending count at the closed threshold gives a strict contradiction). These are aggregate and individual structure bounds on a hypothetical code, not a construction or proof of exact antipodality. They do not imply the 1e-6 error used in the earlier near-antipodal theorem.

The two-component form (5) also shows why improvements of the C5 upper bound transfer directly to constraints on arbitrary independent-set families. If mu_C5<1/4, even B=0 gives a contradiction; if mu_C5=1/4, all variance and L vanish. In particular an isolated planar C5 can never coexist with an independent 18-set in the rest, without any assumption of actual antipodal pairs. To prove the equality case directly, use its positive quadrature weights a_j from Section 3 and give the 18 independent representatives u_i weight 1/3 each. Total mass is 7. Their within-line diagonal contribution is 3/2, the C5 contribution 1/4 and all cross terms nonpositive. Harmonic positivity forces equality at 49/28. Thus each h(u_i.z_j)=0, and the second moment is (1/3)sum u_i u_i^T+sum a_j z_j z_j^T=(7/5)I. Writing q_i=||P_E u_i||^2 for the planar C5 plane, its quadrature moments give q_i/2 and 3q_i^2/8 for the second and fourth projection powers. Therefore h cross energy zero implies q_i=0 or 1/3. Tracing the second moment on E gives sum q_i=27/5, requiring 81/5 nonzero q_i, an impossible integer count.

As a corollary of the R14 theorem, any isolated reflection-symmetric C5 with an independent 18-set in the rest is excluded: a nonplanar C5 has strictly smaller mu than 1/4, and the planar case is just handled. R6's inherited strict gap can also be applied to such a graph by antipodalizing the 18 independent representatives, since all absolute cross inner products are at most 1/2. Thus that previously conditional near-reflection exclusion extends to this graph class, whether or not the original code has exact antipodal pairs. R6's full certificate chain was not rerun in R15; the new capacity and variance results, and the planar equality proof above, are independent of it.

## 6. Adaptive reflection competitor: exact two-variable correction

Use R14's labeling with a fixed vertex 0, the pair A=(1,4), and the pair Y=(2,3) in cyclic order. For any C5 Gram, average under that reflection; put r=(1+g_14)/2, s=(1+g_23)/2. Then 1/4<r<=3/4 and 0<s<1/4. The R14 symmetric masses are

    b=[3/8-(s+r)/2+sr]/[(1-s)(1-r)],
    c=(4r-1)/[8(1-s)(r-s)],
    d=(1-4s)/[8(1-r)(r-s)],
    w=(b,d/2,c/2,c/2,d/2).

They are positive and sum to one. The R14 theorem proves that the energy of w on the reflected average is at most 1/4, but applying w unchanged to the original Gram may lose too much. Let H=h[G] and V have columns e_1-e_4 and e_2-e_3. Set Q=V^T H V, v=V^T H w. Every corrected weight w+Vt with |t_1|<=d/2, |t_2|<=c/2 is feasible, and its exact energy is

    w^T H w + 2v^T t + t^T Q t.

Q is positive definite. Indeed h(t)-t^4/4 has normalized dimension-five Gegenbauer coefficients 1/70,1/5,2/7 in degrees 0,2,4. Moreover the fourth tensor Gram is strictly PD on five distinct projective lines: for each i multiply four linear forms, one vanishing on each other line but nonzero at u_i, to separate its tensor from the other four. There are no antipodal lines in a strict C5. Hence H >= G^{circ 4}/4 >0. The unique two-variable box minimizer is found exactly by testing -Q^{-1}v if in the box and the four edges (minimize a one-variable convex quadratic and clip to the edge); all corners are included in that procedure. Let R=-min_{box}(2v^Tt+t^TQt)>=0. Then

    mu(G)<= E_pi^* = w^T h[G] w - R.                      (9)

If the unconstrained solution lies in the box, R=v^TQ^{-1}v. Write Gbar for the reflected average. Setting D_pi=1/4-w^T h[Gbar]w>=0 by R14, and Delta_pi=w^T(h[G]-h[Gbar])w, gives the explicit necessary condition at a hypothetical high-value residual:

    mu(G)-1/4 <= Delta_pi-D_pi-R.

This retains the R14 geometric loss and subtracts an additional, data-dependent reduction. It works for every C5 Gram, not only near-reflection or full-support configurations. In conjunction with (5) it gives a certificate on a general candidate graph:

    324/(27/2-B) + 1/E_pi^* <=28                          (10)

for every reflection and every independent-18-set distribution in the remainder, if an isolated C5 is present. E_pi^*>0 by harmonic positivity. A violation is a rigorous exclusion, and does not require R6.

**Exact full-rank asymmetric box.** The following center matrix has diagonal 1 and the displayed integer entries divided by 10^6:

    1000000  -932814  495519   371674  -742596
    -932814  1000000 -773869   -15749   455333
     495519  -773869 1000000  -620958   210951
     371674   -15749 -620958  1000000  -896717
    -742596   455333  210951  -896717  1000000

Each of the ten distinct off-diagonal entries varies independently by +/-10^-6. The verifier uses rational LDL inertia and the row-sum perturbation bound 4*10^-6 to certify the three smallest eigenvalues exceed respectively 1/25000, 1/2000, 3/2000 on the entire box. This implies rank five and spectral tail exceeding 5/52^2, so no common plane places all five points within 1/52. The strict C5 inequalities hold throughout. Every reflection defect exceeds 0.22. Exact interval evaluation of all five uncorrected R14 competitors yields energy >0.251 throughout the box (this concerns those competitors, not the true minimum). Correcting at the center using the reflection fixed at vertex 1 produces positive weights; the nearby fixed rational weights in the original labeling

    (263794,58169,301043,236001,140993)/1000000

certify mu<0.2497 throughout the entire box. The bound on the box uses |h'(t)|<=7/2 for |t|<=1, so perturbing any off-diagonal by eps increases a probability-weighted energy by at most (7/2)eps. This is genuinely beyond the old uniform near-reflection and near-plane radii and beyond the five *unchanged* R14 competitors. It is not claimed to lie outside every other proof obtained in earlier rounds.

**Exact limitation of this method.** Correcting only the two antisymmetric directions cannot prove the whole five-point inequality, even with the R6 positive gap. Use the rational half-angle slopes (0,16/100,59/100,92/100,247/100), and the planar unit vectors (-1)^i((1-t_i^2)/(1+t_i^2),2t_i/(1+t_i^2)). The strict C5 and unit conditions hold by exact rational dot products. The five exact two-variable box minima from (9) all exceed 1/4+1/43200; the smallest is approximately 0.25008809136867727. Yet the true mu is exactly 1/4 by the quadrature proof. Hence even-mass reoptimization or a different comparison must be retained. The rational witness is an obstruction to a particular certificate family, NOT a counterexample to the five-point inequality or a 41-code.

## 7. Verification, references, and scope

Run `python verify_r15.py` (standard library only). This checks the polynomial identities, all 1024 labeled 5-vertex graph cases, the exact finite capped-cycle cases, all component/variance and threshold arithmetic, the rational ten-parameter box (including inertia and interval energies), and the exact planar limitation of the adaptive reflection competitor. Numerical discovery scripts are optional; they use NumPy and seeded searches, and are not relied on for proofs. The sampled search has no global coverage significance. The analytic arguments above, not merely the finite checker, establish the continuous claims.

The R14 exact reflection verifiers were rerun successfully; their original proof and source are bundled in `R14-reference-proof.md` and the two `r14_verify_*.py` scripts. The full R6--R13 chain was not rerun; the R6 gap is used only for the explicitly marked inherited comparison and the numerical threshold in the planar witness, not for the main component and trade results. No external peer review, Lean formalization or priority claim. There were no dispatchable subagents in this environment. The R15 strategy deliberately shifted some effort from special rank-three contact systems to general deep graph constraints.

Literature consulted:
- Tejasvi Singh Tomar, *The kissing numbers in dimensions five and seven are at most 43 and 132*, arXiv:2611.00376 (2026). The reported 43 is from rational second-level Lasserre certificates, not independently replayed here. See also the current MathWorld kissing-number table.
- Henry Cohn and Isaac Rajagopal, *Variations on Five-Dimensional Sphere Packings*, Discrete & Computational Geometry 76 (2026), DOI 10.1007/s00454-026-00841-x, arXiv:2412.00937. Multiple 40-point examples; not a global upper proof.
- Alec Kriebel, public research record https://aleckriebel.github.io/Math/research/kissing-number-5/ and GitHub claims ledger. Prior deep graph independence and sparse graph reductions and limited unweighted C5 energy certificates must not be confused with a full solution.
- Kurt M. Anstreicher, *Improved Linear Programming Bounds for Antipodal Spherical Codes*, DCG 28 (2002), 107-114, for the classical projective/antipodal LP framework.

The harmonic capacity identity is an elementary block optimization of a standard positive kernel. This report does not claim priority on the principle or on the older C5 constant. The new work within this project is the explicit component classification, quantitative independent-set trade budget and its extensions to nonantipodal candidates, and the corrected reflection certificates/witnesses. A complete literature search for these specific statements is not established.

**Remaining problem:** the general nonsymmetric five-point bound mu<=1/4 remains unproved; graphs with arbitrary nonbipartite components and graphs without an isolated C5 and an independent 18-set in its complement are not covered by the new conditional results. Even solving the five-point bound would not automatically settle all 41-point configurations. No global kissing-number bound was improved and no construction of 41 points was found. No research result was uploaded to GitHub.
