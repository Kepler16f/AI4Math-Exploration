# Foundations of the signed-prefix certificates

This file proves the common preliminaries used by Geo16.md,
Geo16B.md, Geo16C.md, Lens70.md and Lens72.md. References to older
notes in those files are for provenance only; these preliminaries
suffice without the older files. All vectors are in R⁵.

## Quartic energies

For a measure of mass M on the unit sphere let S=∫xxᵀ, T=∫x⊗⁴.
Take h(t)=t⁴−t²/4 and loss −h(t), nonnegative when |t|≤1/2.
Let C(B)=sym(I⊗B) on symmetric matrices with full symmetrization by
averaging. Its adjoint contracts two tensor entries and
C* C(B)=(9B+tr(B)I)/6, directly by the six placements of I.
Put S'=S−(M/5)I and T'=T−(3M/35)C(I). Contracting T' gives S'
and its double trace is zero. The energy is

    ∫∫h(x·y)=‖T‖²−‖S‖²/4=M²/28+D,  D=‖T'‖²−‖S'‖²/4.

Indeed ‖C(I)‖²=35/3. More generally the norm squared ‖W‖_d²=
‖W‖²−‖tr W‖²/4 on symmetric fourth tensors of zero double trace
is positive definite: by contraction the scalar-scalar block of
W as an operator on Sym₅ is zero, and its off-block vector is
(tr W)/√5, so

    ‖W‖_d²=‖W|traceless×traceless‖²_F + .15 ‖tr W‖².

This proves the stated decomposition of D since C(I) acts by 2/3
on traceless matrices, and the traceless block of T is the second
moment of xxᵀ−I/5. The dual squared norm on arbitrary symmetric U
is ‖U‖²−3(trtr U)²/35 + (2/5)‖(tr U)₀‖², obtained by pairing
against U♯ as displayed in Lens70.md.

## Lens polynomial

For u·v=γ∈[1/2,1), set y=√(2−2γ), d=1−y, t=y², s=4−t. Use the
orthogonal unit directions b=(u+v)/√s and c=(u−v)/√t. For any
anchor a safe to both u,v write p=√s |a·b|, q=√t |a·c|. Then
q≤y and p+q≤1. For z and K as specified in the relevant verifier
(in Lens70 use z=.5−.3d and K=1+1.26d), define

    A=yz²/2,  D=2A−(y+2z)/2,
    B=−z²−2zy+3A+(y+2z)/2,  C=−1+A−D,
    U(a)=K [ A p²(1−p²)+Bq²+Cq⁴+D p²q² ].

Here D denotes a coefficient, not a defect. U is the restriction
of a homogeneous quartic after multiplying the degree-two terms
by a·a. Its value is nonnegative by concavity in p²: at p=0 use
B,B+Ct≥0, and at p=1−q expansion gives K q(y−q)(z−q)². The stated
positivity checks and K>0 hold by construction or the Bernstein
tests. Denote also the symmetric coefficient tensor by U. Its
only nonzero entries up to permutations are G_ij=U_iijj, in
the b,c and three orthogonal directions o. Dividing out K gives

    G_bb/K=As(1−s),  G_cc/K=t(B+Ct),
    G_bc/K=(As+Bt+Dst)/6,  G_bo/K=As/6,  G_co/K=Bt/6.

Consequently ‖U‖²=3‖G‖²−2Σ_i G_ii², tr U is diagonal of the
row sums, and trtr U is their sum. For 19 unit anchors and Q
sum of unordered pair losses, direct energy and Riesz pairing
give the exact formula

    ‖T'−U♯‖_d²+2Q+2Σ_a U(a)
       = 19/14 + 2(57/35)trtr U + ‖U‖_*².

This is the shift used in both lens notes.

## Greedy order and signed Gram rounding

Let N be the anchor count. Delete a maximum incident loss vertex
at each step backwards. The first k anchors have total loss Q_k
and maximum incident loss d_k. A deletion from j removes ≥2Q_j/j,
so Q_k≤k(k−1)Q/[N(N−1)]. Each of the N−k prior deletions removed
at least d_k by comparison with the maximizing vertex in the
retained prefix. Thus Q_k+(N−k)d_k≤Q. Since Q_k≥d_k this also
bounds each individual loss by Q/(N−k+1).

For the k-vertex Gram G, use B_ii=2, and B_ij=0 at G_ij²≤1/8,
otherwise B_ij=sgn G_ij. If each possible loss is ≤u(1/4−u)
where 1/8≤u≤1/4, the larger of G_ij² and 1/4−G_ij² is at least
u, hence the smaller is at most (1/u) times its loss. This
controls the errors in B∘B/4 versus G∘G. In all cases here
nonzero positions have |G_ij|≥.418. For a contact put
e=.5−|G_ij|; then e≤.082 and e≤r·loss/.918 for r=1/u.

## Verified four-sets

If B_ij B_ik B_jk=−1 the nominal relation is B_i=B_ij B_j+B_ik B_k
on the three participating rows. By sign switches the triangle may
be made all negative. Failure at a fourth vertex means that the
three rounded entries on that row have nonzero sum. Up to reversing
the row signs and permuting the triangle these are precisely
(−1,1,1),(0,0,1),(0,1,1),(1,1,1). The triverify.cpp tests in the
notes prove that on every such failure the four-vertex loss l and
maximum incident loss d' satisfy l+m d' > bound/100000, where m
and bound are the first two arguments. An optional third argument
omits (0,0,1). In a box of its six inner products, a lower bound for
each loss is the minimum at endpoints or zero, by concavity in the
squared entry. If this does not exclude the box, fixed or proposed
integer vectors are tested for strictly negative upper bound of their
Gram quadratic form, inconsistent with positive semidefiniteness.
The initial intervals, with contacts in [.35,.5] up to sign and
noncontacts in [−.36,.36], contain the true entries by the choice of
cutoff. Consecutive closed subboxes cover their parent. All comparisons
are integer; unresolved boxes cause failure. With S=10⁷, |v_i|≤10010,
the quadratic form test fits signed 64 bits; scaled quartic loss tests
fit signed 128 bits (at most 54·4·10²⁸·10⁵ plus the threshold).
Whenever a failure is impossible, a negative triangle forces the
whole nominal column by the relation above.

## Signed rank filter and generation

Let R(Y) be the Frobenius distance to PSD matrices of rank ≤5.
Let C be symmetric supported on the diagonal and contacts, with
entries bounded by 5/8. Testing against 2G gives

    R(B+C)²−‖C‖² ≤ 8r Q_k.

Indeed each unordered zero pair costs 8G_ij²≤8r·loss and a
contact pair costs at most 8e(e+5/8)≤8r·loss. This is the rank
filter used in all certificates, with Q_k replaced by its greedy
upper bound. By orthogonal diagonalization R² sums squared negative
eigenvalues and squared positive eigenvalues beyond the largest
five. For integers q (32 or 64) with qC integral and even, the
code uses odd p=1,3,...,95 to count eigenvalues of B+C below −p/q
and above p/q (the latter count reduced by five, clipped at zero).
Multiplying their sum by increments of p² starting from zero and
adding gives a lower bound for q²R². Subtract ‖qC‖² and apply
the displayed inequality. The same procedure gives an integer
lower bound on Q in millionths by division rounded down. The
preliminary filter uses C=0 and one odd threshold just above
the admissible radius, plus a separate upper eigenvalue bound on
B∘B−(4/5)J.

All inertia calculations use fraction-free elimination. For the
integer matrix M, start with previous=1, use diagonal pivot, replace
the trailing entries by (pivot·M_ij−M_ik M_kj)/previous, and
set previous=pivot. By the bordered determinant identity the pivots
are successive leading principal minors. The matrices tested are
identity modulo two; odd divisors are invertible modulo 2¹²⁸.
Newton iteration t←t(2−zt), starting t=z, computes the inverse of
odd z since z²=1 modulo 8. The number of sign changes in the pivot
sequence beginning with 1 equals the negative inertia by LDLᵀ.
Hadamard's bound ensures all signs are exact. For the signed tests
row norms are bounded by √((2.625q+95)²+(k−1)(1.625q)²), below
459 for k≤14 and 265 for k=15. For the other shifts see the
individual notes. Floating eigenvectors supply proposals only.

Starting at k=1, ordinary candidates are extended by every ternary
new column up to its overall sign, enforcing the old negative
triangles. Once a negative triangle involving the new column forms,
the two old columns force the entire new column; incompatibilities
are discarded. Any omitted further check would only retain more
candidates. For exceptional columns the notes give the full-support
enumeration. Signed-permutation equivalences are verified explicitly
by checking all required entries of B; hashing merely groups
candidates. Any representative admits a corresponding next extension
up to the same switches and permutations. All inequalities apply to
an entire prefix independent of its internal ordering. Consequently
absence of representatives at the final tested size rules out an
actual configuration.

