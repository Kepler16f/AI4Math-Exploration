import A081097.Orbits
import A081097.Bounds
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.LinearCombination
import Mathlib.NumberTheory.Divisors

namespace A081097.OrbitBoundBridge
open Orbits

/-- Positive common scales whose squares divide the absolute norm. -/
def normScales (D : ℕ) : Finset ℕ :=
  (Finset.Icc 1 D).filter (fun g => g^2 ∣ D)

/-- Root residues in the canonical interval of representatives. -/
def rootResidues (m q : ℕ) : Finset (Fin q) :=
  Finset.univ.filter (fun r => (q : ℤ) ∣ (r.val : ℤ)^2 - (m : ℤ))

/-- The unestimated sum of the root counts for each squared divisor of the norm. -/
def normRootBound (m D : ℕ) : ℕ :=
  ∑ g ∈ normScales D, (rootResidues m (D/g^2)).card

def rawOrbitBound (m : ℕ) : ℕ :=
  normRootBound m (m-1) + normRootBound m (2*m-1)

private theorem normQuot_pos {D g : ℕ} (hD : 0 < D) (hg : g ∈ normScales D) :
    0 < D / g^2 := by
  obtain ⟨hgg, hd⟩ := Finset.mem_filter.1 hg
  have hp : 0 < g := (Finset.mem_Icc.1 hgg).1
  exact Nat.div_pos (Nat.le_of_dvd hD hd) (pow_pos hp 2)

/-- A coprime reduced Pell pair supplies a root residue and the slope congruence.
The Bézout argument also works when the reduced modulus is one. -/
private theorem exists_root_residue {m q X Y : ℕ} (hq : 0 < q)
    (hC : X.Coprime Y)
    (hN : (X : ℤ)^2 - (m : ℤ)*(Y : ℤ)^2 = -(q : ℤ)) :
    ∃ r : Fin q, (q : ℤ) ∣ (r.val : ℤ)^2 - (m : ℤ) ∧
      (q : ℤ) ∣ (X : ℤ) - (r.val : ℤ)*(Y : ℤ) := by
  let A := Nat.gcdA X Y
  let B := Nat.gcdB X Y
  let L : ℤ := A^2*(m:ℤ)*(Y:ℤ) + 2*A*B*(X:ℤ) + B^2*(Y:ℤ)
  have hBez : A*(X:ℤ) + B*(Y:ℤ) = 1 := by
    have h := Nat.gcd_eq_gcd_ab X Y
    rw [show X.gcd Y = 1 from hC] at h
    dsimp [A, B]
    linear_combination -h
  have hLY : L*(Y:ℤ) = 1 + (q:ℤ)*A^2 := by
    dsimp [L]
    linear_combination -A^2*hN + (A*(X:ℤ)+B*(Y:ℤ)+1)*hBez
  let t : ℤ := (X:ℤ)*L
  let rem : ℤ := t % (q:ℤ)
  have hqZ : (0:ℤ) < (q:ℤ) := by exact_mod_cast hq
  have rem0 : 0 ≤ rem := Int.emod_nonneg _ hqZ.ne'
  have remq : rem < (q:ℤ) := Int.emod_lt_of_pos _ hqZ
  let r : Fin q := ⟨rem.toNat, by
    have hc := (Int.toNat_lt_toNat hqZ).2 remq
    simpa using hc⟩
  have hr : (r.val : ℤ) = rem := Int.toNat_of_nonneg rem0
  have hDiv : (X:ℤ)*L = (r.val:ℤ) + (q:ℤ)*(t/(q:ℤ)) := by
    rw [hr]
    exact (Int.emod_add_ediv t (q:ℤ)).symm
  refine ⟨r, ⟨- (t/(q:ℤ))*((X:ℤ)*L+(r.val:ℤ)) - L^2 +
      (m:ℤ)*A^2*(L*(Y:ℤ)+1), ?_⟩,
    ⟨(t/(q:ℤ))*(Y:ℤ) - (X:ℤ)*A^2, ?_⟩⟩
  · linear_combination -((X:ℤ)*L+(r.val:ℤ))*hDiv +
      L^2*hN + (m:ℤ)*(L*(Y:ℤ)+1)*hLY
  · linear_combination (Y:ℤ)*hDiv - (X:ℤ)*hLY

set_option genInjectivity false in
private structure SignatureData (m D : ℕ) (a : Coord) where
  g : ℕ
  g_mem : g ∈ normScales D
  X : ℤ
  Y : ℤ
  hx : a.x = (g : ℤ)*X
  hy : a.y = (g : ℤ)*Y
  hn : X^2 - (m : ℤ)*Y^2 = -((D/g^2 : ℕ):ℤ)
  r : Fin (D/g^2)
  root : ((D/g^2 : ℕ):ℤ) ∣ (r.val : ℤ)^2 - (m : ℤ)
  slope : ((D/g^2 : ℕ):ℤ) ∣ X - (r.val : ℤ)*Y

private theorem signatureData_exists {m D : ℕ} (hm : 2 ≤ m) (hD : 0 < D)
    {u a : Coord} (ha : Seed m u a) (hN : norm m a = -(D:ℤ)) :
    Nonempty (SignatureData m D a) := by
  have hx := (cutoff_iff hm ha.1).1 ha.2.1
  have hy := coord_y_pos hm ha.1 hx
  let x := a.x.toNat
  let y := a.y.toNat
  let g := x.gcd y
  let X := x / g
  let Y := y / g
  have hxCast : (x:ℤ) = a.x := Int.toNat_of_nonneg hx.le
  have hyCast : (y:ℤ) = a.y := Int.toNat_of_nonneg hy.le
  have hxN : 0 < x := by omega
  have hg : 0 < g := Nat.gcd_pos_of_pos_left y hxN
  have hX : a.x = (g:ℤ)*(X:ℤ) := by
    rw [← hxCast]
    exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)).symm
  have hY : a.y = (g:ℤ)*(Y:ℤ) := by
    rw [← hyCast]
    exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)).symm
  let Q : ℤ := (m:ℤ)*(Y:ℤ)^2 - (X:ℤ)^2
  have hQ : (g:ℤ)^2 * Q = (D:ℤ) := by
    unfold norm at hN
    rw [hX,hY] at hN
    dsimp [Q]
    linear_combination -hN
  have hDZ : (0:ℤ) < (D:ℤ) := by exact_mod_cast hD
  have hQpos : 0 < Q := pos_of_mul_pos_right (hQ.symm ▸ hDZ) (sq_nonneg (g:ℤ))
  let q := Q.toNat
  have hqCast : (q:ℤ) = Q := Int.toNat_of_nonneg hQpos.le
  have hq : 0 < q := by omega
  have hDq : g^2*q = D := by exact_mod_cast (show (g:ℤ)^2*(q:ℤ)=(D:ℤ) by rwa [hqCast])
  have hg2 : 0 < g^2 := pow_pos hg 2
  have hDiv : g^2 ∣ D := ⟨q,hDq.symm⟩
  have hg_le : g ≤ D := by
    have hh : g^2 ≤ D := Nat.le_of_dvd hD hDiv
    nlinarith [Nat.zero_le (g-1), Nat.mul_le_mul_left g (show 1 ≤ g by omega)]
  have hg_mem : g ∈ normScales D := Finset.mem_filter.2
    ⟨Finset.mem_Icc.2 ⟨hg,hg_le⟩,hDiv⟩
  have hqEq : q = D/g^2 := Nat.eq_div_of_mul_eq_right hg2.ne' hDq
  have hNorm : (X:ℤ)^2 - (m:ℤ)*(Y:ℤ)^2 = -(q:ℤ) := by rw [hqCast]; dsimp [Q]; ring
  have hC : X.Coprime Y := Nat.coprime_div_gcd_div_gcd hg
  obtain ⟨r, hr, hs⟩ := exists_root_residue hq hC hNorm
  let R : Fin (D/g^2) := Fin.cast hqEq r
  have hrVal : R.val = r.val := rfl
  refine ⟨⟨g,hg_mem,X,Y,hX,hY,?_,R,?_,?_⟩⟩
  · rwa [← hqEq]
  · rwa [hrVal,← hqEq]
  · rwa [hrVal,← hqEq]



private theorem signature_eq {m D : ℕ} (hm : 2 ≤ m) (hD : 0 < D)
    {u a b : Coord} (hu : unitCongr m u) (he : 1 < emb m u)
    (hgen : ∀ v : Coord, unitCongr m v → 1 ≤ emb m v →
      ∃ n : ℕ, iterate m u n ⟨1,0⟩ = v)
    (ha : Seed m u a) (hb : Seed m u b)
    (A : SignatureData m D a) (B : SignatureData m D b)
    (hg : A.g = B.g) (hr : A.r.val = B.r.val) : a = b := by
  have hq := normQuot_pos hD A.g_mem
  have hqZ : ((D/A.g^2 : ℕ):ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  exact orbit_seed_eq_of_equal_root_signature hm hu he hgen ha hb hqZ
    A.hx A.hy (by simpa only [hg] using B.hx) (by simpa only [hg] using B.hy)
    A.hn (by simpa only [hg] using B.hn)
    A.slope (by simpa only [hg,hr] using B.slope) A.root

/-- The bounded scale and slope signature inject the seeds of a fixed norm
into the disjoint union of finite modular-root sets. -/
theorem fixed_norm_seed_card_le {m D : ℕ} (hm : 2 ≤ m) (hD : 0 < D)
    {u : Coord} (hu : unitCongr m u) (he : 1 < emb m u)
    (hgen : ∀ v : Coord, unitCongr m v → 1 ≤ emb m v →
      ∃ n : ℕ, iterate m u n ⟨1,0⟩ = v)
    (S : Finset Coord)
    (hS : ∀ a ∈ S, Seed m u a ∧ norm m a = -(D:ℤ)) :
    S.card ≤ normRootBound m D := by
  classical
  let tag (a : {a // a ∈ S}) : SignatureData m D a.val :=
    Classical.choice (signatureData_exists hm hD (hS a.val a.property).1 (hS a.val a.property).2)
  let f (a : {a // a ∈ S}) : Σ g : ℕ, Fin (D/g^2) := ⟨(tag a).g,(tag a).r⟩
  have hF : ∀ a ∈ S.attach, f a ∈ (normScales D).sigma (fun g => rootResidues m (D/g^2)) := by
    intro a _
    exact Finset.mem_sigma.2 ⟨(tag a).g_mem,Finset.mem_filter.2
      ⟨Finset.mem_univ _,(tag a).root⟩⟩
  have hinj : Set.InjOn f (↑S.attach : Set {a // a ∈ S}) := by
    intro a _ b _ h
    have hg : (tag a).g = (tag b).g := congrArg Sigma.fst h
    have hr : (tag a).r.val = (tag b).r.val := congrArg (fun z => z.2.val) h
    apply Subtype.ext
    exact signature_eq hm hD hu he hgen (hS a.val a.property).1 (hS b.val b.property).1
      (tag a) (tag b) hg hr
  have H := Finset.card_le_card_of_injOn f hF hinj
  simpa only [Finset.card_attach, Finset.card_sigma, normRootBound] using H

/-- The total count of common-window seeds is bounded by the raw sum of
the modular root counts for the two possible negative norms. -/
theorem seed_card_le_rawOrbitBound {m : ℕ} (hm : 2 ≤ m)
    {u : Coord} (hu : unitCongr m u) (he : 1 < emb m u)
    (hgen : ∀ v : Coord, unitCongr m v → 1 ≤ emb m v →
      ∃ n : ℕ, iterate m u n ⟨1,0⟩ = v) :
    (seeds_finite hm u).toFinset.card ≤ rawOrbitBound m := by
  classical
  let S := (seeds_finite hm u).toFinset
  let D₁ := m-1
  let D₂ := 2*m-1
  let S₁ := S.filter (fun a => norm m a = -(D₁:ℤ))
  let S₂ := S.filter (fun a => norm m a = -(D₂:ℤ))
  have hS (a : Coord) : a ∈ S ↔ Seed m u a := by simp [S]
  have hD₁ : (D₁:ℤ) = (m:ℤ)-1 := by
    dsimp [D₁]
    rw [Int.ofNat_sub (by omega : 1 ≤ m)]
    norm_num
  have hD₂ : (D₂:ℤ) = 2*(m:ℤ)-1 := by
    dsimp [D₂]
    rw [Int.ofNat_sub (by omega : 1 ≤ 2*m)]
    push_cast
    ring
  have hUnion : S = S₁ ∪ S₂ := by
    ext a
    constructor
    · intro h
      have ha := (hS a).1 h
      rcases ha.1.1 with h₁ | h₂
      · have h₁' : norm m a = -(D₁:ℤ) := by rw [h₁,hD₁]; ring
        exact Finset.mem_union.2 (Or.inl (Finset.mem_filter.2 ⟨h,h₁'⟩))
      · have h₂' : norm m a = -(D₂:ℤ) := by rw [h₂,hD₂]; ring
        exact Finset.mem_union.2 (Or.inr (Finset.mem_filter.2 ⟨h,h₂'⟩))
    · intro h
      rcases Finset.mem_union.1 h with h₁ | h₂
      · exact (Finset.mem_filter.1 h₁).1
      · exact (Finset.mem_filter.1 h₂).1
  have hDisjoint : Disjoint S₁ S₂ := by
    apply Finset.disjoint_left.2
    intro a h₁ h₂
    have H₁ := (Finset.mem_filter.1 h₁).2
    have H₂ := (Finset.mem_filter.1 h₂).2
    have hmZ : (2:ℤ) ≤ (m:ℤ) := by exact_mod_cast hm
    rw [hD₁] at H₁
    rw [hD₂] at H₂
    omega
  have H₁ := fixed_norm_seed_card_le hm (D := D₁) (by dsimp [D₁]; omega) hu he hgen S₁
    (fun a ha => ⟨(hS a).1 (Finset.mem_filter.1 ha).1,(Finset.mem_filter.1 ha).2⟩)
  have H₂ := fixed_norm_seed_card_le hm (D := D₂) (by dsimp [D₂]; omega) hu he hgen S₂
    (fun a ha => ⟨(hS a).1 (Finset.mem_filter.1 ha).1,(Finset.mem_filter.1 ha).2⟩)
  change S.card ≤ normRootBound m D₁ + normRootBound m D₂
  rw [hUnion, Finset.card_union_of_disjoint hDisjoint]
  exact Nat.add_le_add H₁ H₂



/-- The root-count sum is the convolution with the square indicator,
written on the natural divisor antidiagonal. -/
theorem normRootBound_eq_antidiagonal (m D : ℕ) :
    normRootBound m D =
      ∑ x ∈ D.divisorsAntidiagonal, (if x.1 = 0 then 0 else if IsSquare x.1 then 1 else 0) *
        (rootResidues m x.2).card := by
  classical
  by_cases hD : D = 0
  · subst D
    have hI : Finset.Icc (1 : ℕ) 0 = ∅ := Finset.Icc_eq_empty (by omega)
    simp [normRootBound,normScales,hI,Nat.divisorsAntidiagonal_zero]
  have hDpos : 0 < D := Nat.pos_of_ne_zero hD
  calc
    normRootBound m D =
        ∑ x ∈ D.divisorsAntidiagonal.filter (fun x => IsSquare x.1),
          (rootResidues m x.2).card := by
      unfold normRootBound
      refine Finset.sum_bij (fun g _ => (g^2,D/g^2)) ?_ ?_ ?_ ?_
      · intro g hg
        have hDvd := (Finset.mem_filter.1 hg).2
        exact Finset.mem_filter.2 ⟨Nat.mem_divisorsAntidiagonal.2
          ⟨Nat.mul_div_cancel' hDvd,hD⟩,⟨g,by change g^2 = g*g; rw [pow_two]⟩⟩
      · intro g _ h _ hEq
        exact Nat.pow_left_injective (n := 2) (by decide) (congrArg Prod.fst hEq)
      · intro x hx
        obtain ⟨hprod, _⟩ := Nat.mem_divisorsAntidiagonal.1 (Finset.mem_filter.1 hx).1
        obtain ⟨g,hg⟩ := (Finset.mem_filter.1 hx).2
        have hpow : x.1 = g^2 := by simpa only [pow_two] using hg
        have hgn : g ≠ 0 := by
          intro h
          have hh := hprod
          rw [hpow,h] at hh
          simp at hh
          exact hD hh.symm
        have hgpos := Nat.pos_of_ne_zero hgn
        have hP : g^2 * x.2 = D := by rw [← hpow]; exact hprod
        have hdiv : g^2 ∣ D := ⟨x.2,hP.symm⟩
        have hle : g ≤ D := by
          have h1 := Nat.le_of_dvd hDpos hdiv
          have h2 := Nat.mul_le_mul_left g (show 1 ≤ g by omega)
          nlinarith
        have hq : D/g^2 = x.2 := (Nat.eq_div_of_mul_eq_right
          (pow_ne_zero 2 hgn) hP).symm
        exact ⟨g,Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hgpos,hle⟩,hdiv⟩,
          Prod.ext hpow.symm hq⟩
      · intro g _
        rfl
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x hx
      have h1 : x.1 ≠ 0 := by
        intro h
        have hg := (Nat.mem_divisorsAntidiagonal.1 hx).1
        rw [h,zero_mul] at hg
        exact hD hg.symm
      by_cases hs : IsSquare x.1 <;> simp [h1,hs]

end A081097.OrbitBoundBridge
