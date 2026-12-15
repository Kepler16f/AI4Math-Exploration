# A two-extension exclusion through 7/10

Private proof, 5-dimensional kissing geometry. This strengthens
../Lens19Shifted.md; it is not a full kissing bound. For 19 mutually
safe unit lines (absolute dot at most 1/2) and two arbitrary unit
vectors u,v individually safe to all 19 lines,

    |u·v| cannot lie in [1/2,7/10].

Consequently in a 16-pair + 9-residual configuration every deep edge
whose endpoints have three independent common nonneighbors has dot
strictly below −.7. In particular this applies to every deep C9 edge
when the deep graph is C9. The bound does not exclude C9 by itself.

## Shift and lifted spectrum

Use the lens notation, polynomial U, and zero-double-trace norm from
../Lens19Shifted.md, with the same polynomials but d in [0,.22541].
Indeed 1−√(2−2γ)≤1−√(.6)<.22541. As there U evaluates nonnegatively
on each anchor (B,B+Ct≥0 below). Take T the sum of the nineteen fourth
powers, T'=T−(57/35)sym(I⊗I), r=trtr U, q=tr U, and set

    U♯=U−(3r/35)sym(I⊗I)+(2/5)sym(I⊗(q−rI/5)).
    W=T'−U♯,   δ=.133.

This is the Riesz representative in the d-norm: by contraction
tr U♯=(8/5)(q−rI/5), so ⟨U♯,Y⟩−⟨tr U♯,tr Y⟩/4=⟨U,Y⟩ for trtr Y=0.
As in that note, for Q=sum of unordered anchor losses t²(1/4−t²),

    ‖W‖_d²+2Q ≤ 19/14+2(57/35)r+‖U‖_*² < δ.

View symmetric fourth tensors as self-adjoint operators on Sym₅
of dimension 15. Let H be identity on traceless matrices and act
by √(2/7) on multiples of I. Put

    N=HTH,         N₀=(38/35)I₁₅ + H U♯ H.

Indeed the isotropic tensor of mass 19 has eigenvalues 38/35 on
the traceless sector and 19/5 on the scalar sector. The scalar
diagonal of W vanishes and its vector of off-block entries is
tr W / √5. Therefore

    ‖N−N₀‖_F²=‖W‖²−(2/7)‖tr W‖²≤‖W‖_d² < δ−2Q.

In decreasing order the eigenvalues obey

    λ₁(N₀)≤1.2085,   λ₁₃(N₀)≥1.171.

Here is the exact verification using checklens.py. With G_ij=U_iijj
in lens coordinates, q diagonal with entries q_i, put

    V_ij=G_ij+(1+2·1_{i=j})[(q_i+q_j−2r/5)/15−r/35].

These are precisely U♯_iijj. All components of U♯ not obtained by
permuting such indices vanish. In the 10 off-diagonal directions the
shift of the eigenvalue is 2V_ij, hence the upper bound holds in all
ten and the lower bound in nine (omit the lens b,c pair). On diagonal
matrices, the shifted Rayleigh quotient is xᵀVx/(xᵀSx) with S=I+J/2
and J all ones, by undoing H (S=H⁻²). The two contrasts among the
last three coordinates have the already checked shift 2V₃₄. For
the upper bound on the remaining three-dimensional subspace evaluate
(1.2085−38/35)S−V in the basis of the first two coordinates and the
constant on the last three. For the lower bound on a two-dimensional
subspace use V−(1.171−38/35)S on the span of (t,−s,0,0,0) and
(0,0,1,1,1); this proves the requisite count 9+2+2=13. Positivity
follows from leading principal minors. All univariate inequalities,
including the lens and defect bounds, are checked using rational
Bernstein coefficients on four equal subintervals.

## Rank interlacing and rounding

Take the backward greedy order of ../Anchor193575.md. For k≤14 set
m=19−k, Q_k the prefix loss and d_k maximum incident loss. Then

    Q_k≤k(k−1)Q/342,  Q_k+m d_k≤Q,   d_k≤Q/(m+1).

Use the following prior caps before each size, justified successively:

    k         1..12      13       14
    Q         .0665      .06245   .0545

Thus d_k≤.01165. As in Geo16.md, B denotes double the true prefix
Gram G rounded to integers (cut at squared product 1/8); squared
product errors are at most 5.4 times the losses. The lifted prefix
Gram of H(xxᵀ) is A=G∘G−J/7. Its rounded version A₀=B∘B/4−J/7 satisfies

    ‖A−A₀‖_F ≤ 5.4 √(2Q_k d_k) ≤ 5.4 Q/√(2m).

Let α_i=λ_i(A), in decreasing order. Standard rank interlacing
since N is a 15-dimensional PSD sum with m rank-one terms outside
this prefix yields λ_i(N)≥α_i and λ_{i+m}(N)≤α_i for i+m≤15.
For real x_1≥...≥x_k put

    J(x) = Σ_i (x_i−1.2085)_+² + Σ_{i≤k−6} (1.171−x_i)_+².

Taking x=α, every strictly positive high term charges eigenvalue i
of N and every strictly positive low term charges i+m≤13. These
indices cannot overlap since all high indices precede all low
indices. Consequently J(α)≤‖N−N₀‖_F² by Hoffman–Wielandt. The
square root of J is distance to a product of intervals; applying
the same spectral inequality to A,A₀ gives

    √J(λ(A₀)) < √(δ−2Q) + 5.4 Q/√(2m).                         (1)

The right side decreases in Q, using 5.4²δ<2m. Also the filter
λ₁(B∘B−.8J)≤4.8+111/50 is necessary: the left side is at most
4 λ₁(A₀) ≤ 4(1.2085+√δ). The signed rank filter and rank witnesses
of Geo16.md apply unchanged with 342 instead of 240 since d_k has
the same bound.

## Exact enumeration

In the negative triangle test of Geo16.md a failing quadruple of
loss l and maximal incident loss d' must have l+m d'≤Q. The checks
below exclude every such violation at all three stages. Hence we
need only the ordinary forced-column extension described there.

In lens1.cpp inertia(), Rfail(), filter() and the generation loop
are as in Geo16.md with the indicated constants; weak() is not used.
In pressure() the floating eigensolver proposes individual threshold
tests. For each i test an odd p and even q, divisible by 7, using
shifted(p,q) which counts eigenvalues of A₀ above p/(4q). If this
count exceeds zero-based i, λ_{i+1} is above the threshold, else
it is below. For the applicable term of J add the resulting squared
deviation rounded down to millionths. Only positive contributions in
the proved direction are used. Here q=154 for k≤13 and 112 for k=14,
p/(4q) lies between .5 and 1.7. Row norms of the shifted matrices
are below 610 for k≤13 and 450 for k=14. Thus 610¹³ and 450¹⁴ bound
corresponding leading minors and are below 2¹²⁷. Inertia at the
other shifts meets the bounds from Geo16.md with the shifted
frame row norm now below 250. All matrices are identity modulo two.

Given lower bound z/10⁶ on J, to disprove (1) at Q≥w/10⁶ test

    a=200m·10⁶,   b=54² w²,   x=a(z−133000+2w)−b,
    x>0  and  x²>4ab(133000−2w).

This is just squaring twice. Values w with 2w>133000 are impossible
directly; for 0≤w≤66500 all scaled comparisons fit signed 128 bits.
Start at the rank-derived lower bound on Q (in millionths, rounded
down); if no exclusion then locate the last integer w not excluded
by binary search. hi records the maximum of these last integers
for retained classes, giving the strict upper bound (hi+1)/10⁶.
At k=12,13 the counts were 121 and 22 with hi=60793 and 53107,
respectively, proving the two next prior caps. At k=14 no class
survived. See lens1.log.

## Replay

    python3 checklens.py
    g++ -O3 -std=c++20 triverify.cpp -o triverify
    for row in "7 6650" "6 6245" "5 5450"; do ./triverify $row || exit 1; done
    g++ -O3 -std=c++20 lens1.cpp -o lens1
    ./lens1

Run with assertions enabled. No numerical output is trusted to
eliminate any signed Gram. This is a finite mathematical certificate,
not a Lean formalization.

