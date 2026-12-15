# A .720 lens exclusion and a nonlinear cut up to .830

Private proof; depends only on Foundations.md, the interlacing argument
of Lens70.md and the verifiers below. It does not establish that nine
residual points are impossible.

For 19 mutually safe unit lines in R⁵ and unit vectors u,v each safe
to them, put γ=|u·v|. Then γ cannot lie in [1/2,.72]. If instead
.72≤γ≤.83, flip v if necessary so u·v=γ and put x=γ−.72. For
each anchor a set p=|a·(u+v)|, q=|a·(u−v)|. Then

    2 Σ_a max(0, .0969 p²(1−p²) + (.242+.61x) q²
                  − (.350+1.49x) q⁴ − (.902+1.27x) p²q²)
        < 1.5x + 6x².                                         (A)

For a deep edge ij in a 16+9 configuration, use any three independent
common nonneighbors as extra anchors, take u=x_i, v=−x_j so that
p=|G_ia−G_ja|, q=|G_ia+G_ja|. This gives γ>.72, and (A) where
applicable even after omitting any anchors from the left. For C9,
edge 01 uses extra anchors 3,5,7.

## One shifted-spectrum test

As in Lens70.md write N=HTH and Q for the sum of unordered anchor
losses. The test proved here is

    ‖N−N₀‖_F² + 2Q > .157                                      (B)

for ANY symmetric 15-dimensional target N₀ with
λ₁(N₀)≤1.2105, λ₁₃(N₀)≥1.1745 (decreasing order).
No geometric representation of the target is needed. Suppose the
contrary. Use the proof of (1) in Lens70.md with these endpoints
in J, .157 in place of .133, ≤ in place of strict < in (1), and
the r of the following table in place of 5.4:

    k       1..10     11      12       13      14
    Q cap   .0785    .0785   .0785    .075    .0695
    r       4.8      4.9     5        5.2     5.4

Indeed (1/r)(1/4−1/r)≥cap/(20−k). The right side
√(.157−2Q)+rQ/√(2m), m=19−k, is decreasing since r²·.157<2m.
All previously listed inertia bounds apply. In the integer test
for a lower bound z/10⁶ on J replace 133000 by 157000 and 54 by
10r. All signed comparisons remain within 128 bits.

The four-set thresholds T_t are:

    t          0      1      2      3      4      5      6       7     8      9
    10⁶T_t  14500  23300  31200  39000  46500  54500  62450  70000 77500 78500

The verifier below checks l+t d'>T_t, so negative-triangle consistency
holds through k=10. At k=11..14 the 'easy' tests rule out all but
type (0,0,1). For each bad four-set, Q>T_m. For two bad four-sets
with intersection of size at most two, put w=m for intersection
size 0 or 1 and w=m−1 for size 2. Then Q exceeds the sum of the
two T-values whose indices split w equally up to one unit, by
adding the losses and deducting at most one shared edge. If three
bad four-sets have just a common pair and otherwise disjoint private
vertices, Q exceeds the sum of three T-values whose indices split
m−2 as equally as possible; deduct the shared edge twice. These
are the badtriangle() bounds.

As in Geo16C.md, the exceptional search weak() tries all supports
and all signings modulo overall reversal, including the empty
column if a preceding violation already exists. It keeps a separate
list of exceptional classes with inherited Q floors. Early tests of
the old prefix and support use only squared entries for the pressure
test, with keep=false so pretests do not affect the upper integer
record hi. All true ordinary and exceptional survivors contribute
to hi. At k=11..14 ordinary survivor counts are 1104,298,45,0;
exceptional counts 0,16,0,0. Thus all 16 exceptional extensions
at k=12 die at k=13. The respective hi values 74053 at k=12
and 68242 at k=13 prove the next two prior caps. No k=14 class
remains. This proves (B).

## Lens polynomial consequences

For 1/2≤γ≤.72, use Foundations.md with 0≤d≤.25167,

    z=.5−.24d,   K=1+1.35d.

The polynomial checks in checklens3.py verify that U is nonnegative
on anchors and that N₀ from Lens70.md has exactly the required
bounds in (B). They also give Z<.157, contradicting (B) since
‖N−N₀‖_F²+2Q≤Z−2Σ_a U(a).

For .72≤γ≤.83 use .25166≤d≤.417, x=d−d²/2−.22 and

    z=.5−(.245−1.3x)d,   K=1+(1.385+3.45x−20x²)d.

Here checklens4.py verifies the same spectrum bounds, positivity,
Z<.157+1.5x+6x² and coefficientwise lower bounds on KA,KB,KC,KD
given in (A). Since 0≤p≤1 and U(a)≥0, (B) now proves (A). For
an interval [l,h] of possible x, the right side of (A) can be
upper bounded affinely by (1.5+6(l+h))x−6lh.

## Replay

    python3 checklens3.py
    python3 checklens4.py
    g++ -O3 -std=c++20 triverify.cpp -o triverify
    for row in "9 7850" "8 7850 easy" "8 7750" "7 7850 easy" "7 7000" "6 7500 easy" "6 6245" "5 6950 easy" "5 5450" "4 4650" "3 3900" "2 3120" "1 2330" "0 1450"; do ./triverify $row || exit 1; done
    g++ -O3 -std=c++20 lens3.cpp -o lens3
    ./lens3

Assertions must be enabled. The trailing k=15 row has no parent
classes to test and is not used; both counts are already zero at
k=14. No floating-point result is relied on in an exclusion.

