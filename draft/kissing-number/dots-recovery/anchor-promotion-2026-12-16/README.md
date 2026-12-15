# Anchor promotion: the 18-pair and 42-point exclusions, and residual edge caps

2026-12-15 UTC / 2026-12-16 CST. These are independent mathematical reconstructions of structural conclusions; the original Dots C7/C9 unrestricted geometric certificates and per-graph order-nine exclusions have not been recovered. No global kissing-number improvement is claimed.

## 1. Anchor-promotion inequality

Use the already archived and fully replayed Geo16C theorem (geometry-recovery-2026-12-15/rebuilt_geo16/Geo16C.md): for 16 mutually safe unit directions in R^5 and a probability measure on at most nine further unit directions, the quartic energy E satisfies E>c+2t L, where c=5289/34168=3t/4, t=1763/8542, h(x)=x^4-x^2/4, q=-h, and L is the sum over anchors of integrated q. The exact inequality is valid even when the measure directions are not safe to the anchors; this distinction in Geo16C is essential below. Anchor safety means absolute inner product at most 1/2. The preceding recovery commit replayed the underlying finite enumeration.

Suppose there are r=16+m mutually safe anchors (0<=m<=4) and a probability measure nu on at most 9-m unit directions. Omit any m anchors J, and apply Geo16C to the remaining 16 and the probability measure t sum_{j in J} delta_{u_j} + s nu, with s=1-mt>0. Write L=sum_j integral q(u_j.x) dnu, L_J for the same sum over J, Q_J=sum_{i<j in J}q(u_i.u_j), Q_cross=sum_{i in J,j not in J}q(u_i.u_j). These Q quantities are nonnegative. Expanding both sides exactly gives

    (3/4) m t^2 - 2t^2 Q_J + s^2 E - 2ts L_J
        > c + 2t [t Q_cross + s (L-L_J)].

After cancellation, since c=3t/4,

    E > C_r + K_r L + (2t^2/s^2)(Q_cross+Q_J),
    C_r=c/s, K_r=2t/s.

In particular E>C_r+K_r L without any safety hypothesis on the measure points. For a measure safe to every anchor, E>C_r. The constants are:

| r | max measure support | C_r | K_r |
|---|---:|---:|---:|
| 17 | 8 | 5289/27116 | 3526/6779 |
| 18 | 7 | 1763/6688 | 1763/2508 |
| 19 | 6 | 5289/13012 | 3526/3253 |
| 20 | 5 | 5289/5960 | 1763/745 |

Since C_20>3/4, 21 mutually safe unit directions are impossible (choose a point mass on the last one). This is also known from the ordinary quartic harmonic argument.

## 2. Complete exclusion of 41 points with at least 18 exact antipodal pairs

Select 18 exact pairs and one representative from each. All five remaining points are safe to every selected representative. Their deep graph (edges for dot strictly below -1/2) is triangle-free: three pairwise deep points would have squared vector sum <0. A triangle-free graph on five vertices either has an independent triple or is C5. For example, if alpha<=2 then each neighborhood has size<=2; a vertex of degree<=1 has at least three nonneighbors, among which an independent pair exists, a contradiction. Thus all degrees are 2 and the graph is C5.

For an independent triple uniform weights give E<=1/4. Otherwise the complete five-cycle bound in R15 section 3 gives mu<=37/144. It is applicable regardless of rank. R15's archived verifier was freshly replayed in this round after checking its original SHA-256 manifest; all exact checks passed. In both cases choose a measure with E<=37/144. But section 1 forces E>1763/6688 and the rational difference is 401/60192>0. Contradiction. This excludes all 41-point configurations with >=18 exact pairs, not merely maximal-pair representatives, and uses no unverified Dots graph exclusions or D5 template assumption.

## 3. Complete exclusion of 42 points with at least 17 exact pairs

If at least 18 exact pairs existed, retaining 18 pairs and any five other points would contradict section 2. Suppose exactly 17 pairs, with eight residual points. They are safe to the 17 chosen representatives. The residual deep graph is triangle-free and has independence number at most 3, since an independent four-set would give 21 mutually safe directions. If a residual point has deep degree d<=2, delete its d residual deep neighbors and insert its antipode. This is a legal code of size 43-d>=41 containing >=18 exact pairs. (The original 17 pairs are unchanged, and any conflict with the new point would have been a deleted deep neighbor.) Select 41 points retaining 18 pairs, contradicting section 2. Thus minimum degree>=3; maximum degree<=3 by triangle-freeness and alpha<=3. The graph is cubic.

There is a unique cubic triangle-free 8-vertex graph with alpha<=3: the Wagner graph C8 plus the four opposite chords. To see this, fix a vertex v; its three neighbors A are independent. The remaining four B induce three edges, since there are exactly six edges A-B. The three-edge triangle-free graph on B is a tree, and cannot be a star (its three leaves and v would be independent). Label the path B=b1-b2-b3-b4. Each A vertex must attach to a nonadjacent pair of B vertices. The three available pairs are {b1,b3},{b1,b4},{b2,b4}. Their multiplicities must all be one, from the degrees to A of B (2,1,1,2). This gives the unique type, matched by an exact finite check to C8 plus opposite chords.

Write the Wagner vertices in cyclic order. Each cycle edge has two independent common nonneighbors. Those two directions together with the 17 original representatives are 19 safe anchors; both endpoints of the cycle edge are individually safe to these 19. By Lens72 (the already replayed nineteen-anchor exclusion), every cycle edge has magnitude >18/25. Every deep edge, including each chord, is incident to a distinct such cycle edge. If two incident deep magnitudes are a,b, the endpoints at the other ends have dot <=1/2. The Gram determinant or Cauchy inequality yields

    a <= beta(b)=b/2+sqrt(3(1-b^2)/4), for b>=1/2.

Indeed, with inner product c of the other endpoints, a<=bc+sqrt((1-b^2)(1-c^2)), maximized on [-1,1/2] at c=1/2 when b>=1/2. The function beta is decreasing on [1/2,1]. Taking b>18/25 proves every deep magnitude is <961/1000, using the exact squared comparison in the verifier.

Average the residual Gram matrix under cyclic rotations. It remains PSD and is circulant with first row (1,-a,c,d,-b,d,c,-a), where a is the average cycle-edge magnitude, b the average chord magnitude, and c,d the two shallow-distance means. In particular c,d<=1/2. Its real eigenvalues in Fourier modes 0,1,2 must be nonnegative:

    lambda_0=1-2a+2c+2d-b,
    lambda_1=1-sqrt(2)*a-sqrt(2)*d+b,
    lambda_2=1-2c-b.

Using lambda_0>=0, lambda_2>=0, d<=1/2 gives a+b<=3/2. Using lambda_1>=0 as well instead of d<=1/2 gives 4a<=2+sqrt(2)-(2-sqrt(2))*b. With sqrt(2)<10/7, this implies a<=(6-b)/7. These inequalities involve only averages, not a symmetry assumption on the actual code.

The quartic h is convex on [1/2,1]. Its secants, with exact rational slopes rounded upward, give

    h(x)<=h(18/25)+(21/10)(x-18/25)  for 18/25<=x<=961/1000,
    h(x)<=(7/5)(x-1/2)               for 1/2<=x<=961/1000.

Shallow pairs contribute h<=0. Thus the uniform residual energy satisfies

    E <= 3/32 + [8 h(18/25) + 8(21/10)(a-18/25)
                  + 4(7/5)(b-1/2)]/32.

The numerator's affine part increases in a. For b<=3/4 use a<=(6-b)/7, giving an increasing affine bound in b; for b>=3/4 use a<=3/2-b, giving a decreasing bound. Both meet at a=b=3/4. Substitution gives

    E <= 2350433/12500000 = .18803464
      < 5289/27116 = C_17.

The strict positive gap is 594539693/84737500000. The 17-anchor lower bound of section 1 applies to all eight points and gives the contradiction. Consequently every 42-code has at most 16 exact antipodal pairs. In particular this restores the earlier claimed 42-point consequence without any assumption that all six order-seven graphs other than C7 are excluded or that C7 itself is excluded.

## 4. Compression consequences for 41-point codes

For any independent set S of size s in the full deep graph, let N be its external deep neighborhood. Delete N and insert the antipodes of S (existing antipodes were in N). This gives a code of size 41+s-|N| containing at least s exact pairs. If s>=18 then |N|>=s+1 by section 2. If s=17 then |N|>=17 by section 3. At equality |N|=17 the compressed 41-code has 17 pairs and seven residual points. Without the unrecovered geometric exclusions it cannot be asserted that the residual graph is specifically C7.

For any 41-code with 17 exact pairs, the seven-point residual graph is strictly independently expanding, not just for a pair-maximizing choice: if a nonempty independent I has 0<|N(I)|<=|I|, delete N(I) and add that many antipodes from I, contradicting section 2. If I has empty neighborhood, choose one isolate, delete a vertex of a residual deep edge, and insert the isolate's antipode. If no such edge exists, the residual points together with the original representatives would contain 21 safe directions. All alternatives contradict section 2 or the 21-line bound.

## 5. Near-antipodal caps

For a deep residual edge ab with magnitude >=g>=1/2, the preceding three-point inequality gives a cap beta(g) on the magnitude of each incident deep edge to a third vertex. A third vertex is deep to at most one endpoint by triangle-freeness. Hence q(a.x)+q(b.x)>=-h(beta(g)) if it is deep to an endpoint, and >=0 otherwise. For any probability measure on remaining residual points with mass D on vertices adjacent to either a or b, promote either endpoint to an additional safe anchor. Both choices separately meet the anchor-safety condition; the measure need not be safe to that new anchor. Averaging the two valid inequalities of section 1 and dropping nonnegative original-anchor losses yields

    E > C_(r+1) - (K_(r+1)/2) D h(beta(g))

when r original pairs are present and support size permits promotion.

For 17 original pairs, choose a measure on the other five residual points with E<=37/144 and use D<=1. Exact arithmetic gives a contradiction whenever g>=.998. If those other points contain an independent triple, use uniform weights (E<=1/4), and the same argument rules out g>=.994, even taking D=1. For 16 pairs, if deleting the endpoints leaves an independent four-set, uniform weights give E<=3/16 and rule out g>=.996.

For 16 pairs and two disjoint residual deep edges with magnitudes >=.9995, cross deep edges between the two pairs form a matching (triangle-freeness). Choose one endpoint of each pair in two complementary combinations with no cross deep edge, so both pairs of chosen endpoints are safe and each endpoint occurs once. Promote these two endpoints in each case to reach 18 safe anchors. The five other residual points have a measure with E<=37/144. Average the two valid inequalities as above and use D<=1 for each pair. This forces E>C_18-K_18 h(beta(.9995))>=37/144, a contradiction.

The edge_caps.json ledger applies these sufficient tests to each deep edge of the 176 archived graph types. With an independent k-set after deleting the endpoints, use D=d/k where d counts its vertices adjacent to an endpoint, and search the rational grid g=j/1000 for a sufficient strict upper cap. Verify the final comparison with exact integers and rational square-root upper bounds; optimality of a searched threshold is not asserted. Independently, a deep edge incident to another protected deep edge has cap .961 by Lens72. The value 1000 with method "none" is merely the unit-vector bound, not strict. All 51 order-seven edges and 1313 of the 2185 order-nine edges receive strict caps.

## 6. Reproduction and remaining gaps

Run with assertions enabled:

    python verify_promotions.py ../graph-census /tmp/edge_caps.json
    cmp /tmp/edge_caps.json edge_caps.json

The checker was freshly executed using Python's standard-library rational arithmetic, with all tests passing. The edge ledger was independently reproduced with a second BigInt implementation, matching the local output byte length and FNV-1a64 digest d27c93bd176fcd43. Local SHA-256 of edge_caps.json is f326ef062e6d231163c7152b35d0f5a4e420254bc13b848b6e58aa8d135fc50e. The preceding complete Geo16C and Lens72 replay and the analytical R15 five-cycle proof are required mathematical inputs. No external peer review or Lean formalization is claimed.

The unrestricted order-seven C7 and five noncycle geometric exclusions, the C9 domain, and the original 87/56 order-nine exclusion correspondence remain unresolved recovery tasks. A one-million-node angular search on the ten-edge order-seven graph and three further 400000-node exchange/lens searches did not close their root domains; LP/PSD secant explorations also remained inconclusive. Such searches are not exclusion certificates, and no original leaf counts or arrangements are inferred from them.
