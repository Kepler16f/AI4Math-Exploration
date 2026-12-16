# Quantitative exclusion near the seventeenth antipodal pair

Take 16 exact antipodal pairs in any hypothetical 41-point unit kissing
code in R⁵. No two of the remaining nine points can have inner product
at most −1 + 5.8·10⁻¹². This applies **without** any assumption on the
residual deep graph. The interval is narrow: it proves no exclusion for
the full 16-pair stratum. The radius in the equivalent norm statement
is √(11.6·10⁻¹²): every such residual pair x,y satisfies ‖x+y‖ > √(11.6·10⁻¹²).

Use the independently replayed C7-Full-2026-12-16 package. In a fresh
checkout, replay it first, then run the extra scalar checks:

    (cd ../C7-Full-2026-12-16 && sh replay.sh)
    python3 -B verify.py ../C7-Full-2026-12-16

Adjust the path if needed. The only new computer checks are rational
scalar inequalities, confirmation of the original Lens72 Bernstein
slack, and three replays with a reduced energy floor. The verifier
copies only the lag, four-hit and no-double scripts into a temporary
directory and replaces the threshold 19505089 by 19505050 throughout.
It replays the unmodified trees there (15,251 + 3,797 + 1,583 leaves). No new high-dimensional tree or floating-point test is needed.

## Promotion with an imperfect anchor

Suppose x·y=−s with s≥1−δ, δ=5.8·10⁻¹². Denote the other seven unit
directions by z_i and one representative per exact pair by a_j.
Put ε=2.95·10⁻⁶, u=1/2+ε, r=1/(1+2ε) and e=r x. We will **not**
feed the shortened e to a unit-anchor lemma.

For each z, |x·z|≤u. In fact x·z≤1/2 by hypothesis, and
−x·z ≤ sb+√((1−s²)(1−b²)) for b=y·z≤1/2. The right side increases
for b≤s, so is at most 1/2+√(3δ/2)≤u. Hence |e·z|≤1/2. The same
bound ε on shortening applies to the change in each inner product
whose initial absolute value is at most u.

Set h(v)=v⁴−v²/4 and q=−h. For a probability w on the seven directions,
let E_w be its ordered h-energy and L the sum of its weighted q-losses
against the 16 true lines **and** e. Apply Geo16C to the true lines
and the unit-supported probability t δ_x+(1−t)w, t=1763/8542. This
application requires safety only to the 16 true lines, not between x
and the z_i. Expanding as in the C7 package, dropping only nonnegative
losses between x and those lines, gives

    E_w > 5289/27116 + (3526/6779) [ L + Σ_i w_i (q(x·z_i)−q(e·z_i)) ]
        > .19505050 + .52 L .

Indeed |q'|≤.251 on [−u,u], the bracketed correction is ≥−.251 ε,
and L≥0. The numerical slack is checked as a fraction, not as a
machine double.

## The deletion graph

Strict deep edges are products below −1/2, and a deep triangle is
impossible by squaring the sum. An independent four-set would give
uniform energy at most 3/16. If a vertex has degree at most one,
choose five other points safe to it. They carry a probability of energy
below .255 by the C5 tree or an independent triple. Mixing that probability
and the vertex gives energy at most .75·.255/(.75+.255), using
nonpositive cross terms. Both bounds contradict the preceding floor.

Every nonempty independent set I therefore has more than |I| deep
neighbors. This is immediate for size one and for size three (otherwise
add an independent fourth vertex); for size two a failure leaves at
least three vertices outside I and its neighborhood, and two are
nonadjacent. The seven-vertex census and all five noncycle trees at
.193738 from the C7 package force the seven-cycle.

## Robust Lens72

For a cycle edge z_0,z_1, consider the **unit** anchors consisting of
the 16 true lines, z_3,z_5 and x, and test directions z_0,−z_1. Only x
is possibly unsafe to a test direction, and among anchors just its two
products with z_3,z_5 may be unsafe. All these absolute values are ≤u.

Here are the changes needed in the Lens72 proof to retain its conclusion
γ=−z_0·z_1>.72. In its backward greedy deletion and signed-prefix proof,
replace each unordered cost q(g) incident to x by

    c(g)=max(|q(g)|, q(rg)) .

Keep every other cost unchanged. Write Q' for their total, Q for the
unmodified (possibly signed) total. All new costs are nonnegative.
For each of the 16 safe products c−q≤.251ε; for each of the other two
c−q≤2·.251ε by the derivative bound and q(1/2)=0.

* All spectral and rank calculations use the true unit Gram G and the
  true lifted N; rounding B uses G, not a contraction. The greedy
  inequalities hold for the new costs. All squared-entry and absolute
  error bounds used in the prefix proof hold with those costs: for
  |g|≤1/2 they only increase, and for |g|>1/2 the rounded absolute dot
  is 1/2, |g²−1/4|=|q(g)|/g²≤4c(g) and
  e_g=||g|−1/2|≤4c(g), e_g≤ε. The signed rank test bounds each contact
  by 8e_g(e_g+5/8), by the triangle inequality irrespective of the error
  sign. The interlacing, pressure and integer inertia tests are unchanged.
* For the four-vertex negative-triangle test only, use the Gram with
  all off-diagonals incident to x multiplied by r and diagonal fixed.
  This is PSD: contract that vector by r then add 1−r² to its diagonal.
  These four-set tests require PSD, not rank five. Its contacts still
  have magnitude in [.35,.5], since r/√8>.35; its noncontacts lie in
  [−.36,.36]. The nominal signs and labels from G are therefore covered
  by the original triverify boxes even without rerounding. Each cost
  is at least q of the corresponding contracted entry. Hence every
  four-set lower bound (including the exceptional ones) transfers.
* Consequently Lens72's prefix enumeration implies
  ‖N−N₀‖²_F+2Q'>.157 for every target with its stated spectral bounds.
  To use the opposing Lens72 polynomial estimate, suppose γ∈[.5,.72].
  All anchor evaluations of U except possibly x are nonnegative.
  For x write p=|x·(z_0−z_1)| and v=|x·(z_0+z_1)|, the two lens
  coordinates. We have v≤√(2−2γ)≤1 and p+v≤1+2ε. Replacing p by
  min(p,1−v) changes it by at most 2ε and makes U nonnegative by the
  same polynomial positivity argument. On this interval
  |∂U/∂p|=|K(2Ap(1−2p²)+2Dpv²)|<3.1, since K≤1.34, 0≤A≤1/8,
  |D|≤1. Thus U(x)≥−6.2ε.
* The exact Lens72 checker gives Z≤.157−132792/10⁹. The shift identity
  for the unit anchors is algebraic even with signed losses. Therefore

      ‖N−N₀‖²_F+2Q' ≤ Z−2Σ U +2(Q'−Q)
                    ≤ Z+12.4ε+2(16+4)·.251ε < .157 ,

  a contradiction. This proves the robust lens assertion.

## Transfer of remaining C7 checks

All cyclic edge magnitudes exceed .72; the angle estimates and lag
trees now apply using the promoted energy floor. For the frame put
T₀=Σ_j a_j a_jᵀ+xxᵀ, T=Σ_j a_j a_jᵀ+eeᵀ and ρ=Σ_i z_i z_iᵀ/7.
With unit anchors and mass b on a cycle probability w, the only
modification to the defect upper bound is +2b h(u) for the x terms:

    D ≤ 51/4 + b² E_w + 2b h(u) − (17+b)²/28 .

Take b=3 and the probability with E_w<.2015 from frame/verify7.py
(mask 44336). Tracelessness and (5/12)‖S‖²_F≤D imply λ_max(S)²≤1.92D
for the centered second moment S, so T≼T₀≼4.75 I. Take b=2.2 and
uniform w for the eta argument. Its tree uses the same lags and only
the weaker energy floor .19505. It follows

    tr(Tρ) ≥ tr(T₀ρ) − (u²−1/4)
           > 82/35 − 2.2 h(u) − (u²−1/4) > 2.34 ,

because the change in each squared dot is at most (1−r²)u².

Finally use the shortened e consistently in all hit and price tests.
The 17 directions have norms at most one, pairwise absolute products
at most .5, and absolute products to every residual z_i at most .5.
The hit tests use unit norms only as **upper** bounds on squared norms
of a single direction or an oriented average of k distinct directions
(≤(k+1)/(2k)). Endpoint losses for e are covered by the same L above.
Thus the single-hit, no-double and four-hit trees apply unchanged. The
hinge inequality is pointwise on the cube; its sum uses exactly T, L
and the resulting hit counts. The certified rows at m≥2.34 and the
outer tree contradict the existence of the seven-cycle, as required.
