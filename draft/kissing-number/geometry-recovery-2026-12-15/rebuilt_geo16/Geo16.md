# A rank-complement and pressure certificate for sixteen safe lines

Private proof. For sixteen mutually safe (absolute product ≤1/2) unit
lines in Euclidean dimension five let ν be any probability measure
supported on at most **nine** unit vectors. Assume they are safe to
the sixteen lines, with no mutual restriction among these vectors.
Write h(t)=t⁴−t²/4, q=−h,

    E=∫∫h(x·y)dν(x)dν(y),     L=Σ_i∫q(a_i·x)dν(x).

Then

    E > 5946/38527 + (15856/38527) L
      > .15433332 + .41155553 L.

In particular this applies to every weighting of the nine additional
points in the 16-pair branch. It does not assert a universal bound for
arbitrary support or an exclusion of all such configurations.

## Defect

Set δ=.106, b=1+4δ/63=7928/7875, M=21−16b=38527/7875.
Take the combined measure assigning mass b to each anchor and Mν
elsewhere. Use the notation in ../Anchor193575.md: D is the total
ordered h-energy minus 21²/28 and Q is the sum of q over unordered
anchor pairs with unit masses. Our main assertion is

    D+2Q > δ.

Indeed, this implies the stated E bound by expanding the combined energy
12b²−2b²Q−2bML+M² E, discarding 2(b²−1)Q≥0, and noting
15.75+δ−12b²=(3/4)bM.

Suppose D+2Q≤δ. Greedily delete a maximum-incident-loss anchor
from the end as in ../Anchor193575.md, so for a prefix of k with
loss Q_k and maximum incident loss d_k and m=16−k we have

    Q_k≤k(k−1)Q/240,    Q_k+m d_k≤Q,    d_k≤Q/(m+1).

The induction uses the following prior cap on Q before each step:

    k          1..12     13       14       15
    cap        .053      .0465    .0312    .0233

Thus d_k≤.01165. Write G for the actual k-anchor Gram, B for 2G
rounded at t²=1/8 with off-diagonal labels 0 or ±1 as before.
Since .186(.25−.186)>.01165 and 1/.186<5.4, every pair satisfies
|B_ij²/4−G_ij²|≤5.4 q(G_ij). At contacts the absolute dot is >.431
and e=.5−|G_ij|<.069, with e≤5.81 q(G_ij).

## Spectral tests

Let z=xxᵀ−I/5 in the 14-dimensional traceless symmetric space. Take
the lifted vector either z or (z,√(2/35)), of dimension d=14 or 15
respectively. Write N for the combined second moment of these vectors.
Both have tr N=1.2d and ||N−1.2I||²_F≤D: in dimension 14 use the
standard formula D=||N−1.2I||²_F+.15||∫z||², and the added scalar
coordinate contributes only (4/35)||∫z||².

The true prefix lift Gram A=G∘G−J/c has c=5 or 7 respectively,
J all ones. Its spectrum multiplied by b is bounded termwise by
that of N (zero-padding). The nominal lift Gram A₀=B∘B/4−J/c
has operator error ≤5.4d_k. In particular for dimension 14
λmax(4A₀)<4.8+1.82, used in filter().

A complementary bound in dimension 15 is crucial. There are at most
25−k vectors outside the prefix, so by rank interlacing
λmin(N)≤b λ_{k−10}(A) for k=12,13, with eigenvalues decreasing.
Thus if k=12 and λ₂(A₀)≤337/336 then

    D ≥ [1.2−b(337/336+5.4·.053/5)]² > .017,

contradicting Q≥.0465. If k=13 and λ₃(A₀)≤337/336 and
λ₁(A₀)≥387/280, put ε=1.35Q≥5.4d_k. Then

    δ ≥ D+2Q ≥ 2Q + [1.2−b(337/336+ε)]²
                    + [b(387/280−ε)−1.2]²,

impossible at Q≥.0312: both bracketed quantities are positive, the
right side is increasing on [.0312,.0465], and already >.10647 at
the left endpoint. These are the shifted() tests.

For the pressure test take any PSD W of size k with tr W≤(167/140)d.
By eigenvalue rearrangement and bA dominated by N,

    D ≥ 2 tr(W(A−(1.2/b)I)) − [||W||²_F−(tr W)²/d]/b²
      ≥ 2 tr(W(A−(167/140)I)) − [||W||²_F−(tr W)²/d].

For the first inequality take the decreasing eigenvalues of W padded
to d entries (if k>d, truncate after d, A having rank at most d),
compare against those of N, subtract their mean and complete squares.
If k>d, to justify the full rather than truncated trace, multiply by b²
and use the correction −2.4b times the excess sum of W's eigenvalues
minus their squares plus the increase of (tr W)²/d, which is nonpositive
since tr W≤1.2d and b≥1. In our case k≤15. The second inequality uses
1.2/b≤167/140 and the variance term is nonnegative when k≤d.
For k=15,d=14 either verify the variance sign or use the correction
below.

Put V=4W and p=max(0, max V_ij at contacts, max −V_ij at zeros),
excluding the diagonal. Thus replacing A by A₀ costs at most 5.4pQ_k
in the preceding bound. Consequently

    δ ≥ [2 tr(V(4A₀−(167/35)I))−||V||²_F+(tr V)²/d]/16
         + [2−5.4 p k(k−1)/240] Q.                      (1)

The checker uses only nonnegative coefficients of Q. For k>d note
that the second inequality above still holds directly without
the variance sign: compare the first d eigenvalues with N and apply
the d-entry inequality; adding the extra eigenvalue u≥0 changes its
right side by −(167/70)u−u²+(2 tr W−u)u/d. To avoid any need
for a trace margin on this correction, the checker requires tr W≤
(167/140)d in this case.

In pressure(), W=(h/10) RᵀR/(4·10⁶), with R integer, h=10,…,0.
All tests use scaled integers; jac() merely proposes R. A witness
can reject a candidate or prove the stronger Q cap needed next by
testing (1) at a lower bound on Q.

For the rank test use the variational filter of ../Anchor193575.md
with 43.2 in place of 40.8. In fact the unordered squared variation
is ≤8·5.4 q for a noncontact and ≤8(.069+5/8)5.81 q at a contact.
Thus the test witnesses x/q₀² from inertia there also yield the
lower bound 240 x/(43.2 q₀² k(k−1)) on Q. We floor it to millionths
in lq for (1).

## Overlapping inconsistent triangles

Use the four-vertex negative-triangle test of ../Anchor193575.md
with wider starting intervals [−.36,.36] and [.35,.5] up to sign.
For any failed four-set let l and d' denote its loss and maximum
incident loss. The runs listed below certify

    l+5d'>.053, l+4d'>.0465, l+3d'>.039,
    l+2d'>.0312, l+d'>.0233.

Except for the pattern (0,0,1), two stronger tests give
l+4d'>.053 and l+3d'>.0465. This forces all ordinary negative
triangle relations for k≤11 and k=14,15. At k=12,13 a violation
requires Q>.0465 or Q>.039 respectively, and must be of type (0,0,1).
Moreover any two failing four-sets must intersect in at least THREE
vertices. Otherwise they share at most one edge of loss ≤d_k,
hence Q≥l₁+l₂+(m−1)d_k. For k=12 this exceeds .0312+.0233
by applying the two last tests separately, and for k=13 it exceeds
2·.0233. Both contradict the prior caps.

At k=12,13 weak() examines these possible failures before adding
ordinary columns. All violations involve the new index. Enumerate the
nonempty support and its signs up to negation of the column (an empty
support cannot violate a triangle relation). The old pressure test
and its unsigned extension depend only on squares, so they can be
applied before sign enumeration. badtriangle() checks the type
and pairwise intersections for all violations, then pass() checks
the necessary rank and pressure inequalities. No extension survives.
The old prefix may be represented up to signs and permutation because
every witnessed exclusion is invariant, not a search heuristic.
After the weak check the same forced-column induction as in
../Anchor193575.md applies. The ordinary survivors force Q<.0465
at k=12, Q<.0312 at k=13, Q<.0233 at k=14 by (1) or shifted(),
and none remain at k=15.

## Replay

Compile without disabling assertions:

    g++ -O3 -std=c++20 triverify.cpp -o triverify
    for row in "5 5300" "4 5300 easy" "4 4650" "3 4650 easy" "3 3900" "2 3120" "1 2330"; do ./triverify $row || exit 1; done
    g++ -O3 -std=c++20 v3.cpp -o v3
    ./v3

The last two count columns must both be zero before the timing column;
the final survivor count must be zero as well. All elimination is exact,
as in ../Anchor193575.md: the shifted rank test row norm bounds 459 and
265 hold as before, the shifted 14D-frame row norm is below 230,
and shifted() uses k≤13, row norm below 220. All Hadamard bounds
are below 2¹²⁷ and tested matrices are identity modulo two. Symmetric
elimination uses unsigned modular arithmetic. Signed 128-bit tangent
tests are far within range: entries of RᵀR are bounded by 93,750,000,
tr by 1,406,250,000, and all scaled products by 10³². The triangle
checker permits exactly the same integer PSD proposals as the old
checker. No optimizer output or prior numerical search is needed.

