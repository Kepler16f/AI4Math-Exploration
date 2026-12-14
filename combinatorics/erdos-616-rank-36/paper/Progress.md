# Erdős #616: rank-36 minimum-star constraints
Research note, 2026-12-14.

Assume a 36-uniform counterexample with transversal number at least 8. We use the analytic minimum-pair, star, and small-triple lemmas of Stone's rank-26 geometry, specialized to x=7 and r=5x+1. These do not depend on the rank-31 certificate. Here "minimum" means intersection size 8. Each minimum pair C,D admits eight companions with distinct singleton pivots, meeting each anchor in 8 and with disjoint exteriors outside their two anchors. Any triple with common size u ≤ 7 has the sum of any two pair intersections at most 15+u. Coincident labels never trigger this last hypothesis.

## Uniform repeated-point lower bound

In a star E_i at C,D let W be all points occurring in two or more distinct companions. The pivots and exteriors are disjoint, so W is contained in C△D. Every edge R has at least seven points in W. Otherwise first avoid R∩W with an edge H. Since H,E_1,E_2 have a point in common, there is w∈W outside R. Choose G avoiding (R∩W)∪{w}, which has at most seven points. With m=|R∩G|, the eight traces R∩G∩E_i are disjoint, and small-triple plus |R∩E_i|≥8 gives trace size ≥min(8,m−7). The inequality m≥8 min(8,m−7), with 8≤m≤36, forces m=8 and all eight traces singleton. Stone's star geometry now applies to the same companions at R,G. It implies W⊆R△G, impossible for w. This proof works for r=5x+1 and x≥4, with lower bound x on |R∩W| and x+1 companions.

Consequently for every minimum pair X,Y and arbitrary R,
|R∩X|+|R∩Y|−2|R∩X∩Y|≥7.
In a star at A,B, write a=|A∩C∩D| and b=|B∩C∩D| for distinct companions. Their pair intersection is a+b. Applying the preceding inequality at A,C to R=D gives 8+b−a≥7; at B,C gives 8+a−b≥7. Thus |a−b|≤1 and a+b≥8. Only (4,4),(4,5),(5,5),(5,6),(6,6),(6,7),(7,7) remain up to orientation. Every pairwise-minimum triangle has common intersection at most four.

## Every minimum star contains at least two pairs with intersection ≥9

Across the two projections, each of the eight rows has seven points on each side. For used column degrees d, the total degree is 112, and the total pair count is 224+e if there is just one exceptional pair with excess e above 8 (take e=0 for no exception). The triple count T obeys
6T = 1344+14e+∑ d(d−5)².
When e=0, all 56 triples have intersection ≤4. So T≤224 and every used degree is 5. Each shore has 56 incidences, not divisible by 5. This excludes the all-minimum star without a certificate or pivot lemma.

When there is just one exceptional pair, the 50 triples not containing both endpoints have intersection ≤4. The six remaining triples contain a minimum pair, and the symmetric-difference bound gives triple size ≤4+floor((1+e)/2). Hence ∑ d(d−5)² ≤36 floor((1+e)/2)−14e. For one shore in which the exceptional pair overlaps in a points, ∑d=56 and ∑d(d−5)=2(a−4). A min-plus DP over remaining degree sum and this second statistic gives exact minimum costs 36,40,50,6 for a=4,5,6,7 respectively. The recurrence starts with cost 0 at (0,0), and appends a degree d=1,…,8, adding (d,d(d−5)) to the state and d(d−5)² to cost. This is only a necessary numerical inequality, exact by enumeration of all degree lists. The sum of minimum costs in the two shores exceeds the upper budget for all types except (7,7); shore_degree.py verifies each. The separate one_high_exact.py enumerates stronger aggregated column-type constraints and independently rejects all the six exceptional types.

For (7,7), the two exceptional rows have identical projections on both shores, with 14 shared points. For any ordinary row E, each overlap with these rows is 8 by assumption and consists entirely of points in those identical projections. Hence the three rows have common size 8, but the symmetric-difference bound at the minimum pair E,C with donor D allows at most floor((8+14−7)/2)=7. This rules out (7,7) as the lone exception analytically even without the recurrence. In fact a (7,7) pair forces all twelve pairs incident from its endpoints to the other six rows to be nonminimum.

## Remaining gap
The argument is universe-size free, but does not exclude stars with two or more exceptional pairs. Therefore t(36) is not determined here. Pairwise-minimum complete stars are also excluded uniformly when x+1=2k and k+1 does not divide 2k(2k−1), by the analogous degree concentration at k+1 (under the same general analytic geometry).

## Short fully analytic replacement for both small enumerations
Assume at most one exceptional pair, name its two rows special even if
there is no such pair, and call the other six ordinary. Each projection
column has s special incidences and k ordinary incidences. On either
shore, Σs=14, Σk=42, Σsk=48 and ΣC(k,2)=60. The sum Σs C(k,2)
counts triples with one special row, so on both shores together it is
at most 2*6*5/2*4=120 (all those triangles are minimum). But C(k,2)≥3k−6,
with equality only for k=3 or 4, so the sum on either shore is at least
3*48−6*14=60. Thus every column with s>0 has k=3 or 4, and the corresponding
numbers of special incidences are 8 and 6.

On either shore let p,q be the number of columns (s,k)=(2,3),(2,4),
respectively, so p≤4. The s=0 columns then have Σk=−6+3p+4q,
ΣC(k,2)=3p+6q, hence Σk(k−4)=18−3p. Put
D=Σk(k−3)(k−4) over the whole shore, where the s>0 terms vanish.
Integer k≥0 gives k(k−4)(k−5)≥0, hence D≥2(18−3p)≥12.
Also D=6ΣC(k,3)−228 per shore. The ordinary triples on both shores now
give D_left+D_right≤6*4*C(6,3)−456=24. Equality forces p=4 on each shore and
k∈{0,4,5} in the s=0 columns. The sum Σ_{s=0}k(k−4) must be 6, but its terms
are all 0 or 5, impossible. This proof uses no computer assumptions and
does not need a bound on triple intersections that include both special rows.

## Edge-critical reduction
Choose an edge-minimal finite counterexample by finite avoidance
compactness. Fix an edge A having a minimum neighbor, and let V_A be the
union of all its minimum traces A∩B. If |A∩D|≤14, it is contained in V_A
because all prescribed subtraces of size |A∩D|−7 are realized by edges
minimum to A and D (Stone's analytic trace lemma). If |A∩D|≥15, D contains
every minimum trace: a missing point would give a triple A,B,D of common
size at most 7 and pair-overlap sum at most 22, yet 8+15=23. A critical
7-cover of all edges except D misses V_A; to hit A it uses some y outside
V_A. Any edge containing y must contain V_A (or be A). Replacing y by
any point of V_A hits all edges, contradiction. So all distinct edges
intersect A in at most 14 points; the trace lemma supplies a minimum
neighbor for each. The argument applies at every edge, proving that
all pair intersections are 8…14 in an edge-critical counterexample.

## Triangle saturation rule (edge-critical, scales to r=5x+1)
For a minimum pair C,E and another edge D, write s=|D∩C|−(x+1),
v=|D∩E|−(x+1). Criticality gives 0≤s,v≤x−1. Then s+v≤x, with
equality exactly when D contains C∩E. If D misses part of C∩E,
the small-triple inequality gives u=|CDE|≥s+v+1 and u≤x; hence
s+v≤x−1. If D contains C∩E, the symmetric-difference bound gives
s+v≥x. For any companion F of C,E, |CDF|≤s+1≤x, so small-triple
for CD+DF forces |CDF|=s+1 and |DF|=x+1; in particular F contains
D∩(C\E). The analogous ED+DF inequality puts D∩(E\C) in F.
Together with the pivot this gives 1+s+v≤|DF|=x+1. Thus equality.
This rules out as a local shape any triangle with one minimum pair
and two excesses summing to more than seven in rank 36.
