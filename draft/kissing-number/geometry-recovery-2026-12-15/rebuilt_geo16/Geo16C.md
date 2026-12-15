# A sixteen-line defect of .117 by tracking a single exceptional row

Private proof supplement to Geo16.md and Geo16B.md. No publication,
no claim to resolve arbitrary 16+9 configurations. Under the same
assumptions (sixteen safe lines, at most nine further directions),

    δ=.117,    b=1763/1750,     M=4271/875,     D+2Q>δ.

Thus every weighting ν of the extra points has

    E > 5289/34168 + (1763/4271)L > .15479395 + .41278389 L

when safe against the anchors. As before, the exact fractional
inequality holds without the latter safety requirement.

## Greedy rounding bounds and rank and frame tests

Use the definitions of Geo16.md, the variable cost of Geo16B.md,
and the following successive prior caps and error multipliers r:

    k       1..10   11      12      13      14      15
    cap     .0585   .0585   .0585   .051    .0373   .0254
    r       4.8     5       5.4     5.7     5.6     5.7

Indeed (1/r)(1/4−1/r)≥cap/(17−k), hence the squared-product
rounding cost is bounded by r times the loss. Contact errors e
satisfy e≤.082 and e≤r·loss/.918. The rank cost 8r remains valid:
(.082+5/8)/.918<1. The old frame filter now uses threshold
4.8+111/50, valid since the largest eigenvalue is at most
4(1.2+√δ+5.7·.013). All occurrences of r in v11.cpp use the
integer rr0()=10r. Inertia follows the same bounds as before;
the frame filter now has row norm below 250. New shifted tests
at k=13 have row norm below 460, sufficient as 460¹³<2¹²⁷.

At k=12, if λ₂(A₀)≤337/336 in dimension 15, then Q≥.051
is impossible. Indeed the lower bound

    2Q + [1.2−b(337/336+5.4 Q/5)]²

is increasing and exceeds .11997 already at .051. Thus each
ordinary k=12 class must either pass this spectral check or be
excluded at Q≥.051 by pressure. This is checked in v11.cpp.

At k=13 use the same augmented frame. Apart from cases excluded
by pressure at Q≥.0373 the compressed spectrum satisfies

    λ₃(A₀)≤617/616,   and
    either λ₁(A₀)≥855/616
    or λ₁(A₀)≥775/560, λ₂(A₀)≥783/616.

Let (a_i) denote either list of lower bounds. For Q≥.0373 use
r=5.1 on [.0373,.040], justified by d_k≤.010, and 5.7 on
[.040,.051]. With ε=rQ/4, the sum

    2Q + [1.2−b(617/616+ε)]² + Σ_i [b(a_i−ε)−1.2]²

is a lower bound for D+2Q by the rank argument of Geo16.md;
the first bracket charges the last eigenvalue and the others
charge the first one or two. The brackets remain positive, and
the sum increases on each interval. Its two left endpoint values
exceed .11767 and .11767 in the first case, and .11752 and
.11707 in the second. Both alternatives refute Q≥.0373. At
k=14, pressure alone is applied to Q≥.0254.

## Inconsistent triangles

As before, every inconsistent quadruple has loss l and max
incident loss d'≤d_k, and l+t d' exceeds the following T_t:

    t            0       1       2       3       4       5       6
    T_t          .0145   .0233   .0312   .039    .0465   .0545   .0585

Hence none are possible for k≤10. For k≥11 the extra easy checks
exclude all types except (0,0,1). If two violating four-sets
intersect in ≤1 vertex, Q≥l₁+l₂+m d_k where m=16−k; if they
intersect in exactly 2 vertices, Q≥l₁+l₂+(m−1)d_k. Use t and
t' as equal as possible, summing to m or m−1 respectively, so
Q>T_t+T_t'. This rules out intersections of size ≤2 throughout
except for size 2 at k=12,13, where respectively Q>.0545 or
Q>.0466 follows.

For these latter two sizes a third four-set containing the same
two common vertices and having two private vertices disjoint
from the first two four-sets is impossible. Indeed then Q is
at least l₁+l₂+l₃+(m−2)d_k. For k=12 use 2T₁+T₀=.0611 and
for k=13 use T₁+2T₀=.0523, both above the prior caps.

In weak(), badtriangle() checks these conditions across *all*
violations. For the first failure, a nonempty new column is
mandatory. We test every support and every signing up to global
reversal, applying pressure (which ignores signs) to eliminate
entire supports. As usual the parent prefix is also tested
against the minimal global Q necessary for a failure. At k=11
fifteen exceptional columns survive this search. The program
retains them separately, and at k=12 exhausts every possible next
column including empty support. They all require Q>.0545 from
the k=11 failure. Thus in addition to the usual tests the k=12
rank-complement bound just proved may be used to exclude such
extensions if λ₂(A₀)≤337/336. None remain. Entries in the
'forward' rows count exceptional columns being carried to the next
step. At k=12 no new exceptional rows are carried either, and no
other size has any exceptional survivors. Ordinary extensions of
ordinary classes use the forced-column search unchanged.

## Replay

Run with assertions enabled, in this directory:

    g++ -O3 -std=c++20 triverify.cpp -o triverify
    for row in "6 5850" "5 5850 easy" "5 5450" "4 5850 easy" "4 4650" "3 5100 easy" "3 3900" "2 3730 easy" "2 3120" "1 2540 easy" "1 2330" "0 1450"; do ./triverify $row || exit 1; done
    g++ -O3 -std=c++20 v11.cpp -o v11
    ./v11

The expected 'forward' rows at k=11..15 are 15,0,0,0,0.
The ordinary counts there are 614,235,85,7,0. Both integer
columns immediately preceding the timing column should be zero
at every ordinary size; any failed bootstrap or unresolved
exceptional column triggers an error. No floating-point proposal
has any trusted role in an exclusion.

