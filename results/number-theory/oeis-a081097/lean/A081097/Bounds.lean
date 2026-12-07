import A081097.Orbits
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

namespace A081097

/-- Local divisor-count weight at the prime 2. -/
def twoAdicWeight (e : ℕ) : ℕ :=
  if e ≤ 1 then 1 else 2 * e - 1

theorem prime_at_least_five_factor_square (p e : ℕ) (hp : 5 ≤ p) :
    (e + 1)^2 ≤ p^e := by
  induction e with
  | zero => simp
  | succ e ih =>
    have hs : (e + 1 + 1)^2 ≤ 4 * (e + 1)^2 := by
      nlinarith [Nat.zero_le e, Nat.zero_le (e^2)]
    have hp4 : 4 ≤ p := by omega
    calc
      (e.succ + 1)^2 = (e + 1 + 1)^2 := rfl
      _ ≤ 4 * (e + 1)^2 := hs
      _ ≤ p * (e + 1)^2 := Nat.mul_le_mul_right _ hp4
      _ ≤ p * p^e := Nat.mul_le_mul_left _ ih
      _ = p^e.succ := by rw [pow_succ, mul_comm]

private theorem three_factor_shift (e : ℕ) :
    3 * (e + 2)^2 ≤ 4 * 3^(e + 1) := by
  induction e with
  | zero => norm_num
  | succ e ih =>
    have hs : (e + 3)^2 ≤ 3 * (e + 2)^2 := by
      nlinarith [Nat.zero_le e, Nat.zero_le (e^2)]
    calc
      3 * (e.succ + 2)^2 = 3 * (e + 3)^2 := rfl
      _ ≤ 3 * (3 * (e + 2)^2) := Nat.mul_le_mul_left _ hs
      _ ≤ 3 * (4 * 3^(e + 1)) := Nat.mul_le_mul_left _ ih
      _ = 4 * 3^(e.succ + 1) := by
        rw [show e.succ + 1 = e + 1 + 1 by omega, pow_succ]
        ring

theorem prime_three_factor_square (e : ℕ) :
    3 * (e + 1)^2 ≤ 4 * 3^e := by
  cases e with
  | zero => norm_num
  | succ e => exact three_factor_shift e

private theorem two_adic_factor_shift (e : ℕ) :
    8 * (2 * e + 5)^2 ≤ 25 * 2^(e + 3) := by
  induction e with
  | zero => norm_num
  | succ e ih =>
    have hs : (2 * (e + 1) + 5)^2 ≤ 2 * (2 * e + 5)^2 := by
      nlinarith [Nat.zero_le e, Nat.zero_le (e^2)]
    calc
      8 * (2 * e.succ + 5)^2 = 8 * (2 * (e + 1) + 5)^2 := rfl
      _ ≤ 8 * (2 * (2 * e + 5)^2) := Nat.mul_le_mul_left _ hs
      _ = 2 * (8 * (2 * e + 5)^2) := by ring
      _ ≤ 2 * (25 * 2^(e + 3)) := Nat.mul_le_mul_left _ ih
      _ = 25 * 2^(e.succ + 3) := by
        rw [show e.succ + 3 = e + 3 + 1 by omega, pow_succ]
        ring

theorem two_adic_factor_square (e : ℕ) :
    8 * (twoAdicWeight e)^2 ≤ 25 * 2^e := by
  by_cases he : 3 ≤ e
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le he
    have hw : twoAdicWeight (3 + k) = 2 * k + 5 := by
      unfold twoAdicWeight
      split <;> omega
    rw [hw, Nat.add_comm 3 k]
    exact two_adic_factor_shift k
  · have hlt : e < 3 := by omega
    interval_cases e <;> norm_num [twoAdicWeight]

/-- Product version when all primes in the set are at least five. -/
theorem large_odd_factors_square (s : Finset ℕ) (e : ℕ → ℕ)
    (hs : ∀ p ∈ s, 5 ≤ p) :
    (s.prod (fun p => e p + 1))^2 ≤ s.prod (fun p => p^(e p)) := by
  classical
  revert hs
  induction s using Finset.induction_on with
  | empty => intro hs; simp
  | @insert p s hp ih =>
    intro hs
    have hp5 : 5 ≤ p := hs p (Finset.mem_insert_self _ _)
    have hs5 : ∀ q ∈ s, 5 ≤ q := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hp, Finset.prod_insert hp, mul_pow]
    exact Nat.mul_le_mul (prime_at_least_five_factor_square p (e p) hp5) (ih hs5)

/-- Normalized upper bound for the odd factors of the root-count envelope. -/
theorem odd_factors_square (s : Finset ℕ) (e : ℕ → ℕ)
    (hs : ∀ p ∈ s, p = 3 ∨ 5 ≤ p) :
    3 * (s.prod (fun p => e p + 1))^2 ≤ 4 * s.prod (fun p => p^(e p)) := by
  classical
  by_cases h3 : 3 ∈ s
  · have hrest : ∀ p ∈ s.erase 3, 5 ≤ p := by
      intro p hp
      exact (hs p (Finset.mem_of_mem_erase hp)).resolve_left (Finset.ne_of_mem_erase hp)
    have hsmall := prime_three_factor_square (e 3)
    have hbig := large_odd_factors_square (s.erase 3) e hrest
    have heq : insert 3 (s.erase 3) = s := Finset.insert_erase h3
    rw [← heq, Finset.prod_insert (Finset.not_mem_erase 3 s),
      Finset.prod_insert (Finset.not_mem_erase 3 s), mul_pow]
    calc
      3 * ((e 3 + 1)^2 * ((s.erase 3).prod fun p => e p + 1)^2) =
          (3 * (e 3 + 1)^2) * ((s.erase 3).prod fun p => e p + 1)^2 := by ring
      _ ≤ (4 * 3^(e 3)) * (s.erase 3).prod (fun p => p^(e p)) :=
        Nat.mul_le_mul hsmall hbig
      _ = 4 * (3^(e 3) * (s.erase 3).prod (fun p => p^(e p))) := by ring
  · have hlarge : ∀ p ∈ s, 5 ≤ p := by
      intro p hp
      exact (hs p hp).resolve_left (fun h => h3 (h ▸ hp))
    have h := large_odd_factors_square s e hlarge
    have h' := Nat.mul_le_mul_left 3 h
    omega

/-- The even factor and all the odd ones satisfy the first quadratic bound. -/
theorem first_count_square (s : Finset ℕ) (e : ℕ → ℕ) (k : ℕ)
    (hs : ∀ p ∈ s, p = 3 ∨ 5 ≤ p) :
    6 * (twoAdicWeight k * s.prod (fun p => e p + 1))^2 ≤
      25 * (2^k * s.prod (fun p => p^(e p))) := by
  have h := Nat.mul_le_mul (two_adic_factor_square k) (odd_factors_square s e hs)
  have h' : 4 * (6 * (twoAdicWeight k * s.prod (fun p => e p + 1))^2) ≤
      4 * (25 * (2^k * s.prod (fun p => p^(e p)))) := by
    convert h using 1 <;> ring
  omega

/-- Quadratic form of the strict large-parameter estimate; no square roots are required. -/
theorem count_sum_large {m b₁ b₂ : ℕ} (hm : 54 ≤ m)
    (h₁ : 6 * b₁^2 ≤ 25 * (m - 1))
    (h₂ : 3 * b₂^2 ≤ 4 * (2 * m - 1)) :
    2 * (b₁ + b₂) + 1 ≤ m := by
  have hp₁ : 6 * b₁^2 + 25 ≤ 25 * m := by omega
  have hp₂ : 3 * b₂^2 + 4 ≤ 8 * m := by omega
  have hz₁ : 6 * (b₁ : ℤ)^2 + 25 ≤ 25 * (m : ℤ) := by exact_mod_cast hp₁
  have hz₂ : 3 * (b₂ : ℤ)^2 + 4 ≤ 8 * (m : ℤ) := by exact_mod_cast hp₂
  have hc := sq_nonneg (4 * (b₁ : ℤ) - 5 * (b₂ : ℤ))
  have hb : (2 * ((b₁ : ℤ) + (b₂ : ℤ)))^2 ≤ 54 * (m : ℤ) - 42 := by
    nlinarith only [hz₁, hz₂, hc]
  by_contra hn
  have hn' : m ≤ 2 * (b₁ + b₂) := by omega
  have ha := Nat.mul_le_mul hn' hn'
  have hf := Nat.mul_le_mul_right m hm
  have haz : (m : ℤ) * (m : ℤ) ≤
      (2 * ((b₁ : ℤ) + (b₂ : ℤ))) * (2 * ((b₁ : ℤ) + (b₂ : ℤ))) := by
    exact_mod_cast ha
  have hfz : 54 * (m : ℤ) ≤ (m : ℤ) * (m : ℤ) := by exact_mod_cast hf
  nlinarith only [hb, haz, hfz]

/-- Sharp large-parameter bound for the product envelope on the orbit count.

The two factorizations stand for m−1 and 2m−1. The hypotheses on the factors
are automatic for distinct odd primes. The root-count / orbit argument is
used only in the last inequality supplied as an input. -/
theorem large_orbit_envelope {m R k : ℕ} (hm : 54 ≤ m)
    (s₁ s₂ : Finset ℕ) (e₁ e₂ : ℕ → ℕ)
    (hs₁ : ∀ p ∈ s₁, p = 3 ∨ 5 ≤ p)
    (hs₂ : ∀ p ∈ s₂, p = 3 ∨ 5 ≤ p)
    (hf₁ : 2^k * s₁.prod (fun p => p^(e₁ p)) = m - 1)
    (hf₂ : s₂.prod (fun p => p^(e₂ p)) = 2*m - 1)
    (hR : R ≤ twoAdicWeight k * s₁.prod (fun p => e₁ p + 1) +
      s₂.prod (fun p => e₂ p + 1)) :
    2*R + 1 ≤ m := by
  have h₁ := first_count_square s₁ e₁ k hs₁
  have h₂ := odd_factors_square s₂ e₂ hs₂
  rw [hf₁] at h₁
  rw [hf₂] at h₂
  have h := count_sum_large hm h₁ h₂
  omega

private theorem odd_label_of_mem_factor_profile {n p : ℕ}
    (hp : p ∈ n.primeFactors.erase 2) : p = 3 ∨ 5 ≤ p := by
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
  have hne₂ : p ≠ 2 := Finset.ne_of_mem_erase hp
  have hle : 2 ≤ p := hpr.two_le
  have hne₄ : p ≠ 4 := by
    intro hp₄
    subst p
    exact (by decide : ¬ Nat.Prime 4) hpr
  omega

private theorem factor_profile_value {n : ℕ} (hn : n ≠ 0) :
    2^(n.factorization 2) * (n.primeFactors.erase 2).prod (fun p => p^(n.factorization p)) =
      n := by
  classical
  have hh := Nat.factorization_prod_pow_eq_self hn
  change n.primeFactors.prod (fun p => p^(n.factorization p)) = n at hh
  by_cases h : 2 ∈ n.primeFactors
  · rw [← Finset.insert_erase h, Finset.prod_insert (Finset.not_mem_erase 2 _)] at hh
    exact hh
  · have hz : n.factorization 2 = 0 := by
      apply Finsupp.not_mem_support_iff.mp
      simpa using h
    rw [Finset.erase_eq_of_not_mem h, hz, pow_zero, one_mul]
    exact hh

/-- Explicit upper envelope, using the prime factorization of both norms.
For the odd second norm it deliberately uses the full divisor count, without
needing to filter the inert primes. -/
def coarseOrbitEnvelope (m : ℕ) : ℕ :=
  let n₁ := m - 1
  let n₂ := 2*m - 1
  twoAdicWeight (n₁.factorization 2) *
      (n₁.primeFactors.erase 2).prod (fun p => n₁.factorization p + 1) +
      (n₂.primeFactors.erase 2).prod (fun p => n₂.factorization p + 1)

/-- The canonical factorization envelope implies homogeneous order at most m
for every m ≥ 54. This quantitative step is independent of the orbit argument. -/
theorem large_coarse_orbit_envelope {m R : ℕ} (hm : 54 ≤ m)
    (hR : R ≤ coarseOrbitEnvelope m) : 2*R + 1 ≤ m := by
  have hf₁ := factor_profile_value (n := m-1) (by omega)
  have hf₂ := factor_profile_value (n := 2*m-1) (by omega)
  have h₂z : (2*m-1).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    rintro ⟨c,hc⟩
    omega
  rw [h₂z, pow_zero, one_mul] at hf₂
  exact large_orbit_envelope hm ((m-1).primeFactors.erase 2) ((2*m-1).primeFactors.erase 2)
    (m-1).factorization (2*m-1).factorization
    (fun _ hp => odd_label_of_mem_factor_profile hp)
    (fun _ hp => odd_label_of_mem_factor_profile hp) hf₁ hf₂ hR

/-- The algebraic injectivity step for the orbit signature.

The coordinates here are after division by their common positive gcd, while
g rescales them to the original congruence class. Identical local root
signatures imply multiplication by an integral norm-one pair preserving the
required congruence. No unique factorization hypothesis is used. -/
theorem equal_root_signature_integral_unit
    {m q g x₁ y₁ x₂ y₂ h : ℤ} (hq : q ≠ 0)
    (h₁ : x₁^2 - m*y₁^2 = -q) (h₂ : x₂^2 - m*y₂^2 = -q)
    (hs₁ : q ∣ x₁ - h*y₁) (hs₂ : q ∣ x₂ - h*y₂)
    (hsq : q ∣ h^2 - m)
    (hm₁ : m ∣ g*x₁ + 1) (hm₂ : m ∣ g*x₂ + 1) :
    ∃ u v : ℤ, u^2 - m*v^2 = 1 ∧
      x₂ = u*x₁ + m*v*y₁ ∧ y₂ = u*y₁ + v*x₁ ∧ m ∣ u - 1 := by
  obtain ⟨r₁, hr₁⟩ := hs₁
  obtain ⟨r₂, hr₂⟩ := hs₂
  obtain ⟨r₃, hr₃⟩ := hsq
  obtain ⟨t₁, ht₁⟩ := hm₁
  obtain ⟨t₂, ht₂⟩ := hm₂
  let U := r₁*x₂ + h*y₁*r₂ + y₁*y₂*r₃
  let V := r₁*y₂ - r₂*y₁
  have hU : x₁*x₂ - m*y₁*y₂ = q * U := by
    dsimp [U]
    linear_combination x₂*hr₁ + h*y₁*hr₂ + y₁*y₂*hr₃
  have hV : x₁*y₂ - x₂*y₁ = q * V := by
    dsimp [V]
    linear_combination y₂*hr₁ - y₁*hr₂
  have hx : x₂ = (-U)*x₁ + m*(-V)*y₁ := by
    apply mul_left_cancel₀ hq
    linear_combination x₂*h₁ - x₁*hU - m*y₁*hV
  have hy : y₂ = (-U)*y₁ + (-V)*x₁ := by
    apply mul_left_cancel₀ hq
    linear_combination y₂*h₁ - y₁*hU - x₁*hV
  refine ⟨-U, -V, ?_, hx, hy, ?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero 2 hq)
    calc
      q^2 * ((-U)^2 - m*(-V)^2) = (q*U)^2 - m*(q*V)^2 := by ring
      _ = (x₁*x₂ - m*y₁*y₂)^2 - m*(x₁*y₂ - x₂*y₁)^2 := by rw [← hU, ← hV]
      _ = (x₁^2 - m*y₁^2)*(x₂^2 - m*y₂^2) := by ring
      _ = q^2 * 1 := by rw [h₁, h₂]; ring
  · refine ⟨(-U)*t₁ + g*(-V)*y₁ - t₂, ?_⟩
    linear_combination (-U)*ht₁ - ht₂ + g*hx

/-- For a fixed reduced norm and gcd, a set with no two unit-equivalent
members injects into the modular square roots providing its labels. -/
theorem fixed_norm_scale_seed_bound {m g : ℤ} {q : ℕ} (hq : q ≠ 0)
    (S : Finset (ℤ × ℤ)) (tag : ℤ × ℤ → Fin q)
    (hNorm : ∀ x ∈ S, x.1^2 - m*x.2^2 = -(q : ℤ))
    (hClass : ∀ x ∈ S, m ∣ g*x.1+1)
    (hRoot : ∀ x ∈ S, (q : ℤ) ∣ ((tag x).val : ℤ)^2 - m)
    (hLabel : ∀ x ∈ S, (q : ℤ) ∣ x.1 - ((tag x).val : ℤ)*x.2)
    (hDistinct : ∀ x ∈ S, ∀ y ∈ S, ∀ u v : ℤ,
      u^2 - m*v^2 = 1 → y.1 = u*x.1 + m*v*x.2 →
      y.2 = u*x.2 + v*x.1 → m ∣ u-1 → x = y) :
    S.card ≤ (Finset.univ.filter (fun r : Fin q => (q : ℤ) ∣ (r.val : ℤ)^2 - m)).card := by
  classical
  have hqz : (q : ℤ) ≠ 0 := by exact_mod_cast hq
  apply Finset.card_le_card_of_injOn tag
  · intro x hx
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hRoot x hx⟩
  · intro x hx y hy hxy
    have hy' := hLabel y hy
    rw [← hxy] at hy'
    obtain ⟨u, v, hu, hux, huy, hum⟩ := equal_root_signature_integral_unit hqz
      (hNorm x hx) (hNorm y hy) (hLabel x hx) hy' (hRoot x hx) (hClass x hx) (hClass y hy)
    exact hDistinct x hx y hy u v hu hux huy hum

/-- Modular square roots, independently of their representation by residues. -/
abbrev SquareRoots (q a : ℕ) := {x : ZMod q // x^2 = (a : ZMod q)}

/-- Chinese remainder restricts to an equivalence of square-root sets. -/
noncomputable def squareRootsCRT {d e : ℕ} (hde : d.Coprime e) (a : ℕ) :
    SquareRoots (d*e) a ≃ SquareRoots d a × SquareRoots e a := by
  let E := ZMod.chineseRemainder hde
  refine
    { toFun := fun x => ?_
      invFun := fun y => ?_
      left_inv := ?_
      right_inv := ?_ }
  · have h := congrArg E x.property
    rw [map_pow, map_natCast] at h
    exact ⟨⟨(E x.val).1, congrArg Prod.fst h⟩, ⟨(E x.val).2, congrArg Prod.snd h⟩⟩
  · refine ⟨E.symm (y.1.val, y.2.val), ?_⟩
    apply E.injective
    rw [map_pow, E.apply_symm_apply, map_natCast]
    exact Prod.ext y.1.property y.2.property
  · intro x
    apply Subtype.ext
    exact E.symm_apply_apply x.val
  · intro y
    have h := E.apply_symm_apply (y.1.val, y.2.val)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

private theorem isUnit_of_primePower_reduction_ne_zero {p e : ℕ}
    (hp : p.Prime) (he : 0 < e) (z : ZMod (p^e))
    (hz : ZMod.castHom (dvd_pow_self p he.ne') (ZMod p) z ≠ 0) :
    IsUnit z := by
  haveI : NeZero (p^e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val z]
  apply (ZMod.isUnit_iff_coprime z.val (p^e)).2
  rw [Nat.coprime_pow_right_iff he, Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro hd
  apply hz
  rw [← ZMod.natCast_zmod_val z, map_natCast]
  exact (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).2 hd

/-- Two square roots of a residue nonzero modulo an odd prime can differ
only by the choice of sign, also at arbitrary positive prime-power levels. -/
theorem primePower_squareRoot_eq_or_neg {p e a : ℕ}
    (hp : p.Prime) (hp₂ : p ≠ 2) (he : 0 < e)
    (ha : (a : ZMod p) ≠ 0) {r s : ZMod (p^e)}
    (hr : r^2 = (a : ZMod (p^e))) (hs : s^2 = (a : ZMod (p^e))) :
    s = r ∨ s = -r := by
  let F := ZMod.castHom (dvd_pow_self p he.ne') (ZMod p)
  have hrnz : F r ≠ 0 := by
    intro h0
    have h := congrArg F hr
    rw [map_pow, map_natCast, h0] at h
    exact ha (by simpa using h.symm)
  have hh : (s-r)*(s+r) = 0 := by linear_combination hs - hr
  by_cases hd : F (s-r) = 0
  · have hplus : F (s+r) ≠ 0 := by
      intro h0
      have hx : F s = F r := by simpa only [map_sub, sub_eq_zero] using hd
      have hy : F s + F r = 0 := by simpa only [map_add] using h0
      rw [hx] at hy
      exact hrnz ((ZMod.add_self_eq_zero_iff_eq_zero (hp.odd_of_ne_two hp₂)).1 hy)
    obtain ⟨u, hu⟩ := isUnit_of_primePower_reduction_ne_zero hp he (s+r) hplus
    rw [← hu] at hh
    left
    exact sub_eq_zero.mp ((Units.mul_left_eq_zero u).1 hh)
  · obtain ⟨u, hu⟩ := isUnit_of_primePower_reduction_ne_zero hp he (s-r) hd
    rw [← hu] at hh
    right
    exact eq_neg_of_add_eq_zero_left ((Units.mul_right_eq_zero u).1 hh)

/-- Cardinality version of the odd-prime-power bound. -/
theorem primePower_squareRoot_card_le_two {p e a : ℕ}
    (hp : p.Prime) (hp₂ : p ≠ 2) (he : 0 < e)
    [Fintype (ZMod (p^e))] (ha : (a : ZMod p) ≠ 0) :
    (Finset.univ.filter (fun x : ZMod (p^e) => x^2 = (a : ZMod (p^e)))).card ≤ 2 := by
  classical
  let S := Finset.univ.filter (fun x : ZMod (p^e) => x^2 = (a : ZMod (p^e)))
  change S.card ≤ 2
  by_cases hS : S.Nonempty
  · obtain ⟨r, hr⟩ := hS
    have hr' := (Finset.mem_filter.1 hr).2
    apply le_trans (Finset.card_le_card (t := {r, -r}) ?_) Finset.card_le_two
    intro s hs
    have hs' := (Finset.mem_filter.1 hs).2
    have h := primePower_squareRoot_eq_or_neg hp hp₂ he ha hr' hs'
    simpa using h
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS]

/-- Sum c(e)+c(e−2)+... arising from a squared divisor of p^e. -/
def parityExponentSum (c : ℕ → ℕ) : ℕ → ℕ
  | 0 => c 0
  | 1 => c 1
  | e+2 => c (e+2) + parityExponentSum c e

theorem odd_prime_parityExponentSum_bound (c : ℕ → ℕ)
    (h₀ : c 0 ≤ 1) (h : ∀ k, 0 < k → c k ≤ 2) (e : ℕ) :
    parityExponentSum c e ≤ e+1 := by
  induction e using Nat.twoStepInduction with
  | zero => exact h₀
  | one => exact h 1 (by decide)
  | more e he _ =>
    rw [parityExponentSum]
    have htop := h (e+2) (by omega)
    omega

theorem two_adic_parityExponentSum_bound (c : ℕ → ℕ)
    (h₀ : c 0 ≤ 1) (h₁ : c 1 ≤ 1) (h₂ : c 2 ≤ 2)
    (h : ∀ k, 3 ≤ k → c k ≤ 4) (e : ℕ) :
    parityExponentSum c e ≤ twoAdicWeight e := by
  induction e using Nat.twoStepInduction with
  | zero => exact h₀
  | one => exact h₁
  | more e he _ =>
    rw [parityExponentSum]
    by_cases he₀ : e = 0
    · subst e
      change c 2 + c 0 ≤ 3
      omega
    · have htop := h (e+2) (by omega)
      have hw : twoAdicWeight (e+2) = 4 + twoAdicWeight e := by
        unfold twoAdicWeight
        split <;> split <;> omega
      omega

private theorem pow_two_gcd_of_odd_mod {z : ℤ} (hz : z % 2 = 1) (k : ℕ) :
    Int.gcd ((2 : ℤ)^k) z = 1 := by
  unfold Int.gcd
  rw [Int.natAbs_pow]
  change Nat.Coprime (2^k) z.natAbs
  have hp : Nat.Coprime 2 z.natAbs := by
    apply Nat.prime_two.coprime_iff_not_dvd.2
    intro hd
    have hdz : (2 : ℤ) ∣ z := by
      apply Int.natAbs_dvd_natAbs.mp
      exact hd
    obtain ⟨r, hr⟩ := hdz
    omega
  exact hp.pow_left k

/-- Above modulus 2, a square root of one lies over one of the two signs
modulo the preceding power of two. -/
theorem twoPower_one_squareRoot_sign {k : ℕ} (hk : 0 < k) {x : ℤ}
    (h : (2 : ℤ)^(k+1) ∣ x^2-1) :
    (2 : ℤ)^k ∣ x-1 ∨ (2 : ℤ)^k ∣ x+1 := by
  have hxmod : x % 2 = 1 := by
    by_contra hn
    have hd : (2 : ℤ) ∣ x^2-1 := (dvd_pow_self (2 : ℤ) (by omega : k+1 ≠ 0)).trans h
    obtain ⟨s, hs⟩ := hd
    have hx : x = 2 * (x / 2) := by omega
    rw [hx] at hs
    ring_nf at hs
    omega
  let r := x/2
  have hx : x = 2*r+1 := by dsimp [r]; omega
  obtain ⟨v, hv⟩ := h
  rw [pow_succ] at hv
  by_cases hr : r % 2 = 0
  · left
    have hp : (2 : ℤ)^k ∣ (x-1)*(r+1) := by
      refine ⟨v, ?_⟩
      apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
      linear_combination hv - (x-1)*hx
    exact Int.dvd_of_dvd_mul_left_of_gcd_one hp (pow_two_gcd_of_odd_mod (by omega) k)
  · right
    have hp : (2 : ℤ)^k ∣ (x+1)*r := by
      refine ⟨v, ?_⟩
      apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
      linear_combination hv - (x+1)*hx
    exact Int.dvd_of_dvd_mul_left_of_gcd_one hp (pow_two_gcd_of_odd_mod (by omega) k)

/-- There are at most four canonical residues squaring to one modulo
2^(k+1), for k at least two. -/
theorem twoPower_one_squareRoot_card_le_four {k : ℕ} (hk : 2 ≤ k) :
    (Finset.univ.filter (fun r : Fin (2^(k+1)) =>
      (2 : ℤ)^(k+1) ∣ (r.val : ℤ)^2-1)).card ≤ 4 := by
  classical
  let S := Finset.univ.filter (fun r : Fin (2^(k+1)) =>
    (2 : ℤ)^(k+1) ∣ (r.val : ℤ)^2-1)
  let D : ℤ := 2^k
  let C : Finset ℤ := {1, 1+D, D-1, 2*D-1}
  have hD : 2 ≤ D := by
    have hb : (2 : ℤ)^1 ≤ (2 : ℤ)^k :=
      pow_le_pow_right₀ (by decide) (by omega)
    simpa [D] using hb
  change S.card ≤ 4
  apply le_trans (Finset.card_le_card_of_injOn (t := C) (fun r : Fin (2^(k+1)) =>
                     (r.val : ℤ)) ?_ ?_) Finset.card_le_four
  · intro r hr
    have hrlo : 0 ≤ (r.val : ℤ) := Int.natCast_nonneg _
    have hrhi : (r.val : ℤ) < 2*D := by
      have hrhi' : (r.val : ℤ) < (2 : ℤ)^(k+1) := by exact_mod_cast r.isLt
      simpa only [D, pow_succ, mul_comm] using hrhi'
    have hrdiv := (Finset.mem_filter.1 hr).2
    rcases twoPower_one_squareRoot_sign (by omega : 0 < k) hrdiv with ⟨a,ha⟩ | ⟨a,ha⟩
    · change (r.val : ℤ)-1 = D*a at ha
      have hlow : 0 ≤ a := by
        by_contra hn
        have hb := mul_le_mul_of_nonneg_left (by omega : a ≤ -1) (by omega : 0 ≤ D)
        linarith
      have hup : a ≤ 1 := by
        by_contra hn
        have hb := mul_le_mul_of_nonneg_left (by omega : 2 ≤ a) (by omega : 0 ≤ D)
        linarith
      interval_cases a
      · have eq : (r.val : ℤ) = 1 := by linarith
        simp [C, eq]
      · have eq : (r.val : ℤ) = 1+D := by linarith
        simp [C, eq]
    · change (r.val : ℤ)+1 = D*a at ha
      have hlow : 1 ≤ a := by
        by_contra hn
        have hb := mul_le_mul_of_nonneg_left (by omega : a ≤ 0) (by omega : 0 ≤ D)
        linarith
      have hup : a ≤ 2 := by
        by_contra hn
        have hb := mul_le_mul_of_nonneg_left (by omega : 3 ≤ a) (by omega : 0 ≤ D)
        linarith
      interval_cases a
      · have eq : (r.val : ℤ) = D-1 := by linarith
        simp [C, eq]
      · have eq : (r.val : ℤ) = 2*D-1 := by linarith
        simp [C, eq]
  · intro r hr s hs h
    apply Fin.ext
    change (r.val : ℤ) = (s.val : ℤ) at h
    exact Int.ofNat.inj h

/-- Count a set of inequivalent signatures over a finite family of moduli. -/
theorem tag_sum_card_bound {I X : Type*}
    [Fintype I] (q : I → ℕ) (a : ℕ) (s : Finset X)
    (tag : X → Σ i, Fin (q i)) (htag : Set.InjOn tag s)
    (hroot : ∀ x ∈ s, (q (tag x).1 : ℤ) ∣ ((tag x).2.val : ℤ)^2 - (a : ℤ)) :
    s.card ≤ ∑ i, (Finset.univ.filter (fun r : Fin (q i) =>
      (q i : ℤ) ∣ (r.val : ℤ)^2 - (a : ℤ))).card := by
  classical
  let C (i : I) := Finset.univ.filter (fun r : Fin (q i) =>
      (q i : ℤ) ∣ (r.val : ℤ)^2 - (a : ℤ))
  change s.card ≤ ∑ i, (C i).card
  rw [← Finset.card_sigma]
  apply Finset.card_le_card_of_injOn tag _ htag
  intro x hx
  exact Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, hroot x hx⟩⟩

/-- Two reduced seeds cannot be carried into each other by a positive
congruence-preserving unit of the group generated by the chosen unit. -/
theorem orbit_seed_eq_of_unit {m : ℕ} (hm : 2 ≤ m)
    {u a b v : Orbits.Coord} (hu : Orbits.unitCongr m u) (he : 1 < Orbits.emb m u)
    (hgen : ∀ w : Orbits.Coord, Orbits.unitCongr m w → 1 ≤ Orbits.emb m w →
      ∃ n : ℕ, Orbits.iterate m u n ⟨1, 0⟩ = w)
    (ha : Orbits.Seed m u a) (hb : Orbits.Seed m u b)
    (hv : Orbits.unitCongr m v) (h : Orbits.mul m v a = b) : a = b := by
  have stable {w c d : Orbits.Coord} (hw : Orbits.unitCongr m w)
      (hwE : 1 ≤ Orbits.emb m w)
      (hc : Orbits.Seed m u c) (hd : Orbits.Seed m u d)
      (hcd : Orbits.mul m w c = d) : c = d := by
    obtain ⟨n, hn⟩ := hgen w hw hwE
    have hiter := Orbits.iterate_mul m u c n ⟨1, 0⟩
    rw [Orbits.mul_one, hn, Orbits.mul_comm m c w, hcd] at hiter
    exact (Orbits.seed_decomposition_unique hm hu he hc hd
      (show Orbits.iterate m u n c = Orbits.iterate m u 0 d from hiter)).2
  by_cases hvE : 1 ≤ Orbits.emb m v
  · exact stable hv hvE ha hb h
  · have haP : 0 < Orbits.emb m a := ha.1.2.2
    have hbP : 0 < Orbits.emb m b := hb.1.2.2
    rw [← h, Orbits.emb_mul] at hbP
    have hvP : 0 < Orbits.emb m v := pos_of_mul_pos_left hbP haP.le
    have hstarE : 1 ≤ Orbits.emb m (Orbits.star v) := by
      rw [Orbits.emb_star_inv hv.1 hvP]
      exact (one_le_inv₀ hvP).2 (le_of_lt (lt_of_not_ge hvE))
    have hrev : Orbits.mul m (Orbits.star v) b = a := by
      rw [← h, ← Orbits.mul_assoc, Orbits.mul_comm m (Orbits.star v) v,
        Orbits.mul_star, hv.1, Orbits.one_mul]
    exact (stable (Orbits.unitCongr_star hv) hstarE hb ha hrev).symm

/-- Equal (norm, gcd, modular root) signatures for actual reduced Pell seeds
force equality, even in a nonmaximal quadratic order. -/
theorem orbit_seed_eq_of_equal_root_signature {m : ℕ} (hm : 2 ≤ m)
    {u a b : Orbits.Coord} (hu : Orbits.unitCongr m u) (he : 1 < Orbits.emb m u)
    (hgen : ∀ w : Orbits.Coord, Orbits.unitCongr m w → 1 ≤ Orbits.emb m w →
      ∃ n : ℕ, Orbits.iterate m u n ⟨1, 0⟩ = w)
    (ha : Orbits.Seed m u a) (hb : Orbits.Seed m u b)
    {q g x₁ y₁ x₂ y₂ h : ℤ} (hq : q ≠ 0)
    (hax : a.x = g*x₁) (hay : a.y = g*y₁) (hbx : b.x = g*x₂) (hby : b.y = g*y₂)
    (h₁ : x₁^2-(m : ℤ)*y₁^2 = -q) (h₂ : x₂^2-(m : ℤ)*y₂^2 = -q)
    (hs₁ : q ∣ x₁-h*y₁) (hs₂ : q ∣ x₂-h*y₂) (hsq : q ∣ h^2-(m : ℤ)) : a = b := by
  have hm₁ : (m : ℤ) ∣ g*x₁+1 := by
    obtain ⟨k, hk⟩ := ha.1.2.1
    exact ⟨k, by linarith⟩
  have hm₂ : (m : ℤ) ∣ g*x₂+1 := by
    obtain ⟨k, hk⟩ := hb.1.2.1
    exact ⟨k, by linarith⟩
  obtain ⟨p, r, hN, hp, hr, t, ht⟩ :=
    equal_root_signature_integral_unit hq h₁ h₂ hs₁ hs₂ hsq hm₁ hm₂
  let w : Orbits.Coord := ⟨p, r⟩
  have hw : Orbits.unitCongr m w := ⟨hN, ⟨t, by dsimp [w]; linarith⟩⟩
  apply orbit_seed_eq_of_unit hm hu he hgen ha hb hw
  rcases a with ⟨ax, ay⟩
  rcases b with ⟨bx, by'⟩
  simp only [Orbits.mul, Orbits.Coord.mk.injEq] at *
  dsimp [w]
  constructor
  · linear_combination p*hax + (m : ℤ)*r*hay - hbx - g*hp
  · linear_combination r*hax + p*hay - hby - g*hr

/-- Modular square root count in precisely the canonical-residue convention
used for the orbit tags. -/
def rootCount (q a : ℕ) : ℕ :=
  (Finset.univ.filter (fun r : Fin q => (q : ℤ) ∣ (r.val : ℤ)^2 - (a : ℤ))).card

@[simp] theorem rootCount_zero (a : ℕ) : rootCount 0 a = 0 := by
  have h : (Finset.univ : Finset (Fin 0)) = ∅ := by
    ext r
    exact Fin.elim0 r
  unfold rootCount
  rw [h]
  simp

private theorem rootCount_predicate {q a : ℕ} (r : Fin q) :
    (q : ℤ) ∣ (r.val : ℤ)^2 - (a : ℤ) ↔ (r.val : ZMod q)^2 = (a : ZMod q) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  exact sub_eq_zero

private noncomputable def rootCountEquiv (q a : ℕ) [NeZero q] :
    {r : Fin q // (q : ℤ) ∣ (r.val : ℤ)^2 - (a : ℤ)} ≃ SquareRoots q a := by
  refine
    { toFun := fun r => ⟨r.val.val, (rootCount_predicate r.val).1 r.property⟩
      invFun := fun x => ⟨⟨x.val.val, x.val.val_lt⟩, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · apply (rootCount_predicate _).2
    simpa only [ZMod.natCast_zmod_val] using x.property
  · intro r
    apply Subtype.ext
    apply Fin.ext
    change ((r.val.val : ZMod q).val) = r.val.val
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt r.val.isLt]
  · intro x
    apply Subtype.ext
    exact ZMod.natCast_zmod_val x.val

/-- The canonical-residue count is the size of the ring-theoretic square root set. -/
theorem rootCount_eq_card (q a : ℕ) [NeZero q] :
    rootCount q a = Fintype.card (SquareRoots q a) := by
  classical
  rw [← Fintype.card_congr (rootCountEquiv q a)]
  simp [rootCount, Fintype.card_subtype]

theorem rootCount_mul {d e : ℕ} (hde : d.Coprime e) (a : ℕ) :
    rootCount (d*e) a = rootCount d a * rootCount e a := by
  classical
  by_cases hd : d = 0
  · subst d
    simp
  by_cases he : e = 0
  · subst e
    simp
  letI : NeZero d := ⟨hd⟩
  letI : NeZero e := ⟨he⟩
  letI : NeZero (d*e) := ⟨Nat.mul_ne_zero hd he⟩
  rw [rootCount_eq_card, rootCount_eq_card, rootCount_eq_card,
    Fintype.card_congr (squareRootsCRT hde a), Fintype.card_prod]

/-- The root-count arithmetic function, multiplicative by CRT. -/
def rootArithmetic (a : ℕ) : ArithmeticFunction ℕ :=
  ⟨fun q => rootCount q a, rootCount_zero a⟩

theorem rootArithmetic_multiplicative (a : ℕ) :
    (rootArithmetic a).IsMultiplicative := by
  constructor
  · change rootCount 1 a = 1
    simp [rootCount]
  · intro d e hd
    exact rootCount_mul hd a

private theorem isSquare_factorization {n : ℕ} (hn : n ≠ 0) :
    IsSquare n ↔ ∀ p, Even (n.factorization p) := by
  constructor
  · rintro ⟨s, rfl⟩ p
    have hs : s ≠ 0 := by
      intro h
      simp [h] at hn
    rw [Nat.factorization_mul hs hs, Finsupp.add_apply]
    exact ⟨s.factorization p, rfl⟩
  · intro h
    let r := n.primeFactors.prod (fun p => p ^ (n.factorization p / 2))
    refine ⟨r, ?_⟩
    have hf := Nat.factorization_prod_pow_eq_self hn
    change n.primeFactors.prod (fun p => p ^ n.factorization p) = n at hf
    calc
      n = n.primeFactors.prod (fun p => p ^ n.factorization p) := hf.symm
      _ = n.primeFactors.prod
          (fun p => p ^ (n.factorization p / 2) * p ^ (n.factorization p / 2)) := by
        apply Finset.prod_congr rfl
        intro p hp
        obtain ⟨j, hj⟩ := h p
        rw [hj, ← pow_add]
        congr 1
        omega
      _ = r*r := by simp [r, Finset.prod_mul_distrib]

private theorem isSquare_mul_coprime {d e : ℕ} (hd : d ≠ 0) (he : e ≠ 0)
    (hde : d.Coprime e) : IsSquare (d*e) ↔ IsSquare d ∧ IsSquare e := by
  rw [isSquare_factorization (Nat.mul_ne_zero hd he), isSquare_factorization hd,
    isSquare_factorization he, Nat.factorization_mul hd he]
  constructor
  · intro H
    have H' (p : ℕ) : Even (d.factorization p + e.factorization p) := H p
    have hh (p : ℕ) : d.factorization p = 0 ∨ e.factorization p = 0 := by
      by_contra! h
      have hdp : p ∈ d.primeFactors := by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff]
        exact h.1
      have hep : p ∈ e.primeFactors := by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff]
        exact h.2
      exact (Finset.disjoint_left.1 hde.disjoint_primeFactors) hdp hep
    exact ⟨fun p => (hh p).elim (by intro h; simp [h])
      (by intro h; simpa [h] using H' p), fun p => (hh p).elim
      (by intro h; simpa [h] using H' p) (by intro h; simp [h])⟩
  · rintro ⟨hd', he'⟩ p
    exact (hd' p).add (he' p)

/-- Indicator of the positive squares. -/
def squareIndicator : ArithmeticFunction ℕ :=
  ⟨fun n => if n = 0 then 0 else if IsSquare n then 1 else 0, by simp⟩

theorem squareIndicator_multiplicative : squareIndicator.IsMultiplicative := by
  classical
  constructor
  · change (if 1 = 0 then 0 else if IsSquare (1 : ℕ) then 1 else 0) = 1
    simp
  · intro d e hde
    by_cases hd : d = 0
    · subst d
      simp
    by_cases he : e = 0
    · subst e
      simp
    change (if d*e = 0 then 0 else if IsSquare (d*e) then 1 else 0) =
      (if d = 0 then 0 else if IsSquare d then 1 else 0) *
      (if e = 0 then 0 else if IsSquare e then 1 else 0)
    simp only [hd, he, Nat.mul_ne_zero hd he, if_false, isSquare_mul_coprime hd he hde]
    by_cases hD : IsSquare d <;> by_cases hE : IsSquare e <;> simp [hD, hE]

theorem squareIndicator_prime_pow {p e : ℕ} (hp : p.Prime) :
    squareIndicator (p^e) = if Even e then 1 else 0 := by
  have hne : p^e ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hh : IsSquare (p^e) ↔ Even e := by
    rw [isSquare_factorization hne, hp.factorization_pow]
    constructor
    · intro h
      simpa using h p
    · intro h r
      by_cases hr : p = r
      · subst r
        simpa using h
      · simp [Finsupp.single_apply, hr]
  change (if p^e = 0 then 0 else if IsSquare (p^e) then 1 else 0) = _
  rw [if_neg hne]
  simp only [hh]

/-- Divisor convolution encoding the squared-divisor root count. -/
def squareDivisorConvolution (a : ℕ) : ArithmeticFunction ℕ :=
  squareIndicator * rootArithmetic a

theorem squareDivisorConvolution_multiplicative (a : ℕ) :
    (squareDivisorConvolution a).IsMultiplicative :=
  squareIndicator_multiplicative.mul (rootArithmetic_multiplicative a)

private theorem parityExponentSum_as_range (c : ℕ → ℕ) (e : ℕ) :
    parityExponentSum c e =
      ∑ i ∈ Finset.range (e+1), if Even (e-i) then c i else 0 := by
  induction e using Nat.twoStepInduction with
  | zero => simp [parityExponentSum]
  | one => norm_num [parityExponentSum, Finset.sum_range_succ]
  | more e ih _ =>
    rw [parityExponentSum, ih]
    conv_rhs => rw [show e+2+1 = (e+1)+1+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
    have heq : (∑ i ∈ Finset.range (e+1), if Even (e+2-i) then c i else 0) =
        ∑ i ∈ Finset.range (e+1), if Even (e-i) then c i else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      have hie := Finset.mem_range.1 hi
      have hp : Even (e+2-i) ↔ Even (e-i) := by
        rw [Nat.even_iff, Nat.even_iff]
        omega
      simp only [hp]
    rw [heq, show e+2-(e+1) = 1 by omega, Nat.sub_self]
    simp [Nat.add_comm]

/-- The convolution over divisors of a prime power is exactly the local
parity sum. -/
theorem squareDivisorConvolution_prime_pow {p e : ℕ} (hp : p.Prime) (a : ℕ) :
    squareDivisorConvolution a (p^e) = parityExponentSum (fun j => rootCount (p^j) a) e := by
  rw [squareDivisorConvolution, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal' (f := fun x y => squareIndicator x * rootArithmetic a y),
    Nat.sum_divisors_prime_pow hp, parityExponentSum_as_range]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ e := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
  have hdiv : p^e / p^j = p^(e-j) := by
    conv_lhs => rw [show p^e = p^(e-j)*p^j by rw [← pow_add, Nat.sub_add_cancel hj']]
    exact Nat.mul_div_cancel _ (Nat.pow_pos hp.pos)
  rw [hdiv, squareIndicator_prime_pow hp]
  unfold rootArithmetic
  simp only [ArithmeticFunction.coe_mk]
  split <;> simp

@[simp] theorem rootCount_one (a : ℕ) : rootCount 1 a = 1 := by
  simp [rootCount]

theorem rootCount_odd_prime_power {p j a : ℕ} (hp : p.Prime) (h₂ : p ≠ 2)
    (hj : 0 < j) (ha : ¬ p ∣ a) : rootCount (p^j) a ≤ 2 := by
  letI : NeZero (p^j) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hz : (a : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.natCast_zmod_eq_zero_iff_dvd]
  rw [rootCount_eq_card, Fintype.card_subtype]
  exact primePower_squareRoot_card_le_two hp h₂ hj hz

/-- Pointwise bound for roots reducing to one at powers of two. -/
def twoAdicRootLimit : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | _+3 => 4

theorem rootCount_two_power {j a : ℕ}
    (ha : (2 : ℤ)^j ∣ (a : ℤ)-1) :
    rootCount (2^j) a ≤ twoAdicRootLimit j := by
  have hc : rootCount (2^j) a = rootCount (2^j) 1 := by
    unfold rootCount
    congr 1
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one]
    constructor
    · intro hd
      convert dvd_add hd ha using 1; ring
    · intro hd
      convert dvd_sub hd ha using 1; ring
  rw [hc]
  rcases j with _ | _ | _ | k
  · decide
  · decide
  · decide
  · have ht := twoPower_one_squareRoot_card_le_four (k := k+2) (by omega)
    simpa [rootCount, twoAdicRootLimit, Nat.add_assoc] using ht

private theorem parityExponentSum_mono {c d : ℕ → ℕ} {e : ℕ}
    (h : ∀ k ≤ e, c k ≤ d k) : parityExponentSum c e ≤ parityExponentSum d e := by
  induction e using Nat.twoStepInduction with
  | zero => exact h 0 le_rfl
  | one => exact h 1 le_rfl
  | more e he _ =>
    rw [parityExponentSum, parityExponentSum]
    exact Nat.add_le_add (h _ le_rfl) (he fun j hj => h j (by omega))

private theorem squareDivisorConvolution_odd_factor {p e a : ℕ} (hp : p.Prime)
    (hp₂ : p ≠ 2) (ha : ¬p ∣ a) : squareDivisorConvolution a (p^e) ≤ e+1 := by
  rw [squareDivisorConvolution_prime_pow hp]
  apply odd_prime_parityExponentSum_bound
  · simp
  · intro j hj
    exact rootCount_odd_prime_power hp hp₂ hj ha

private theorem squareDivisorConvolution_two_factor {e a : ℕ}
    (ha : (2 : ℤ)^e ∣ (a : ℤ)-1) :
    squareDivisorConvolution a (2^e) ≤ twoAdicWeight e := by
  rw [squareDivisorConvolution_prime_pow Nat.prime_two]
  have H : parityExponentSum twoAdicRootLimit e ≤ twoAdicWeight e := by
    apply two_adic_parityExponentSum_bound <;> try decide
    rintro (_ | _ | _ | j) hj <;> simp [twoAdicRootLimit]
  exact (parityExponentSum_mono (fun j hj =>
    rootCount_two_power ((pow_dvd_pow (2 : ℤ) hj).trans ha))).trans H

/-- Bound the actual summed square-root count at a norm by its factored
orbit envelope. The even part only needs m congruent to one modulo it. -/
theorem squareDivisorConvolution_le_envelope {q a : ℕ} (hq : q ≠ 0)
    (hqa : q.Coprime a) (h₂ : (2 : ℤ)^(q.factorization 2) ∣ (a : ℤ)-1) :
    squareDivisorConvolution a q ≤
      twoAdicWeight (q.factorization 2) *
        (q.primeFactors.erase 2).prod (fun p => q.factorization p + 1) := by
  classical
  let f := fun p => squareDivisorConvolution a (p^(q.factorization p))
  have hf := (squareDivisorConvolution_multiplicative a).multiplicative_factorization _ hq
  change squareDivisorConvolution a q = q.primeFactors.prod f at hf
  have hOdd : (q.primeFactors.erase 2).prod f ≤
      (q.primeFactors.erase 2).prod (fun p => q.factorization p+1) := by
    apply Finset.prod_le_prod'
    intro p hp
    have hp' := Finset.mem_of_mem_erase hp
    have hprime := Nat.prime_of_mem_primeFactors hp'
    have hne := Finset.ne_of_mem_erase hp
    have hpd := Nat.dvd_of_mem_primeFactors hp'
    have hpa : ¬p ∣ a := by
      intro ha
      exact hprime.not_dvd_one (by
        have hd : p ∣ q.gcd a := Nat.dvd_gcd hpd ha
        simpa only [hqa.gcd_eq_one] using hd)
    exact squareDivisorConvolution_odd_factor hprime hne hpa
  rw [hf]
  by_cases hp₂ : 2 ∈ q.primeFactors
  · rw [← Finset.mul_prod_erase _ f hp₂]
    exact Nat.mul_le_mul (squareDivisorConvolution_two_factor h₂) hOdd
  · have hzero : q.factorization 2 = 0 := by
      apply Finsupp.not_mem_support_iff.mp
      simpa using hp₂
    rw [hzero, Finset.erase_eq_of_not_mem hp₂]
    simpa [hzero, Finset.erase_eq_of_not_mem hp₂, twoAdicWeight] using hOdd

/-- The actual two squared-divisor root sums are bounded by the concrete
factorization envelope at every valid parameter. -/
theorem bothNormConvolutions_le_coarse {m : ℕ} (hm : 2 ≤ m) :
    squareDivisorConvolution m (m-1) + squareDivisorConvolution m (2*m-1) ≤
      coarseOrbitEnvelope m := by
  have hj : (m-1).Coprime m := by
    apply Nat.coprime_of_dvd
    intro p hp hpd hpm
    have hd := Nat.dvd_sub hpm hpd
    have he : m-(m-1)=1 := by omega
    rw [he] at hd
    exact hp.not_dvd_one hd
  have hk : (2*m-1).Coprime m := by
    apply Nat.coprime_of_dvd
    intro p hp hpd hpm
    have hpm' : p ∣ 2*m := dvd_mul_of_dvd_right hpm 2
    have hd := Nat.dvd_sub hpm' hpd
    have he : 2*m-(2*m-1)=1 := by omega
    rw [he] at hd
    exact hp.not_dvd_one hd
  have h₁ : (2 : ℤ)^((m-1).factorization 2) ∣ (m : ℤ)-1 := by
    have ht := Int.natCast_dvd_natCast.mpr (Nat.ordProj_dvd (m-1) 2)
    push_cast [show 1 ≤ m by omega] at ht
    exact ht
  have h₂zero : (2*m-1).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    rintro ⟨t,ht⟩
    omega
  have h₂ : (2 : ℤ)^((2*m-1).factorization 2) ∣ (m : ℤ)-1 := by
    rw [h₂zero, pow_zero]
    exact one_dvd _
  have H₁ := squareDivisorConvolution_le_envelope (by omega : m-1 ≠ 0) hj h₁
  have H₂ := squareDivisorConvolution_le_envelope (by omega : 2*m-1 ≠ 0) hk h₂
  simpa [coarseOrbitEnvelope, h₂zero, twoAdicWeight] using Nat.add_le_add H₁ H₂

/-- The exact root-count orbit sum fits the m-lag homogeneous budget for
every m at or beyond the analytic cutoff. -/
theorem large_squareDivisorConvolutions_bound {m R : ℕ} (hm : 54 ≤ m)
    (hR : R ≤ squareDivisorConvolution m (m-1) + squareDivisorConvolution m (2*m-1)) :
    2*R + 1 ≤ m :=
  large_coarse_orbit_envelope hm (hR.trans (bothNormConvolutions_le_coarse (by omega)))

end A081097
