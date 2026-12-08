import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

namespace A081097

/-- The nested-floor equation in the comment on OEIS A081097. -/
def FloorSol (m n : ℕ) : Prop :=
  (m : ℤ) * (n : ℤ)^2 =
    (n : ℤ) + ⌊Real.sqrt (m : ℝ) * (n : ℝ) *
      ((⌊Real.sqrt (m : ℝ) * (n : ℝ)⌋ : ℤ) : ℝ)⌋

/-- The two admissible integer square equations. -/
def SquareSol (m n : ℕ) : Prop :=
  ∃ (y : ℕ) (j : ℤ), (j = 1 ∨ j = 2) ∧
    (y : ℤ)^2 = (m : ℤ) * (n : ℤ)^2 - 2 * (n : ℤ) + j

/-- The two negative Pell norms in coordinates `x = mn - 1` and `y`. -/
def FloorPellSol (m n : ℕ) : Prop :=
  ∃ (y : ℕ) (j : ℤ), (j = 1 ∨ j = 2) ∧
    ((m : ℤ) * (n : ℤ) - 1)^2 - (m : ℤ) * (y : ℤ)^2 = 1 - (m : ℤ) * j

private theorem sq_sqrt_mul_nat (m n : ℕ) :
    (Real.sqrt (m : ℝ) * (n : ℝ))^2 = (m : ℝ) * (n : ℝ)^2 := by
  rw [mul_pow, Real.sq_sqrt (by positivity)]

/-- The forward implication records the inner floor as well as the square equation. -/
theorem square_and_innerFloor_of_floor {m n : ℕ} (hn : 0 < n) (h : FloorSol m n) :
    ∃ (y : ℕ) (j : ℤ), (j = 1 ∨ j = 2) ∧
      (y : ℤ)^2 = (m : ℤ) * (n : ℤ)^2 - 2 * (n : ℤ) + j ∧
      ⌊Real.sqrt (m : ℝ) * (n : ℝ)⌋ = (y : ℤ) := by
  let z := Real.sqrt (m : ℝ) * (n : ℝ)
  let k : ℤ := ⌊z⌋
  let t : ℤ := (m : ℤ) * (n : ℤ)^2 - (n : ℤ)
  have hz0 : 0 ≤ z := by dsimp [z]; positivity
  have hz2 : z^2 = (m : ℝ) * (n : ℝ)^2 := sq_sqrt_mul_nat m n
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hf : ⌊z * (k : ℝ)⌋ = t := by
    change (m : ℤ) * (n : ℤ)^2 = (n : ℤ) + ⌊z * (k : ℝ)⌋ at h
    dsimp [t]
    omega
  have hk0 : (k : ℝ) ≤ z := Int.floor_le z
  have hk1 : z < (k : ℝ) + 1 := Int.lt_floor_add_one z
  have hk_nonneg : 0 ≤ k := Int.le_floor.mpr (by simpa using hz0)
  have hknat : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk_nonneg
  have ht_real : (t : ℝ) = (m : ℝ) * (n : ℝ)^2 - (n : ℝ) := by
    push_cast [t] <;> rfl
  have hfb : (t : ℝ) ≤ z * (k : ℝ) ∧ z * (k : ℝ) < (t : ℝ) + 1 :=
    Int.floor_eq_iff.mp hf
  rw [ht_real] at hfb
  let e := z * (k : ℝ) - ((m : ℝ) * (n : ℝ)^2 - (n : ℝ))
  let δ := z - (k : ℝ)
  have he0 : 0 ≤ e := by dsimp [e]; linarith only [hfb.1]
  have he1 : e < 1 := by dsimp [e]; linarith only [hfb.2]
  have hd0 : 0 ≤ δ := by dsimp [δ]; linarith only [hk0]
  have hd1 : δ < 1 := by dsimp [δ]; linarith only [hk1]
  have heδ : e + z * δ = (n : ℝ) := by
    dsimp only [e, δ]
    nlinarith only [hz2]
  have hdpos : 0 < δ := by
    rcases lt_or_eq_of_le hd0 with hh | hh
    · exact hh
    · exfalso
      rw [← hh, mul_zero, add_zero] at heδ
      linarith only [heδ, he1, hn1]
  have hδsqpos : 0 < δ^2 := pow_pos hdpos 2
  have hδsq : δ^2 < 1 := by
    nlinarith only [mul_pos (sub_pos.mpr hd1) (show 0 < 1 + δ by linarith only [hd0])]
  let j : ℤ := k^2 - (m : ℤ) * (n : ℤ)^2 + 2 * (n : ℤ)
  have hjR : (j : ℝ) = 2 * e + δ^2 := by
    push_cast [j]
    dsimp only [e, δ]
    nlinarith only [hz2]
  have hjpos : 0 < j := by
    exact_mod_cast (show (0 : ℝ) < (j : ℝ) by linarith only [hjR, he0, hδsqpos])
  have hjlt : j < 3 := by
    exact_mod_cast (show (j : ℝ) < (3 : ℝ) by linarith only [hjR, he1, hδsq])
  refine ⟨k.toNat, j, by omega, ?_, hknat.symm⟩
  rw [hknat]
  dsimp [j]
  ring

theorem square_of_floor {m n : ℕ} (hn : 0 < n) (h : FloorSol m n) :
    SquareSol m n := by
  obtain ⟨y, j, hj, hy, _⟩ := square_and_innerFloor_of_floor hn h
  exact ⟨y, j, hj, hy⟩

/-- A square-equation witness produces the nested floor equation and is its actual inner floor. -/
theorem floor_and_innerFloor_of_square {m n y : ℕ} {j : ℤ}
    (hm : 2 ≤ m) (hn : 0 < n) (hns : ∀ q : ℕ, m ≠ q^2)
    (hj : j = 1 ∨ j = 2) (hy : (y : ℤ)^2 = (m : ℤ) * (n : ℤ)^2 - 2 * (n : ℤ) + j) :
    FloorSol m n ∧ ⌊Real.sqrt (m : ℝ) * (n : ℝ)⌋ = (y : ℤ) := by
  let s := Real.sqrt (m : ℝ)
  let z := s * (n : ℝ)
  have hmR : 2 ≤ (m : ℝ) := by exact_mod_cast hm
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2 = (m : ℝ) := Real.sq_sqrt (by positivity)
  have hs1 : 1 < s := by
    by_contra! hs
    have hmul : s * s ≤ 1 * 1 := mul_le_mul hs hs hs0 zero_le_one
    nlinarith only [hmR, hs2, hmul]
  have hz_gt_n : (n : ℝ) < z := by
    dsimp only [z]
    nlinarith only [mul_pos (sub_pos.mpr hs1) (show (0 : ℝ) < (n : ℝ) by linarith only [hnR])]
  have hz0 : 0 ≤ z := by linarith only [hz_gt_n, hnR]
  have hy0 : 0 ≤ (y : ℝ) := by positivity
  have hz2 : z^2 = (m : ℝ) * (n : ℝ)^2 := sq_sqrt_mul_nat m n
  have hjlow : (1 : ℝ) ≤ (j : ℝ) := by
    exact_mod_cast (show (1 : ℤ) ≤ j by omega)
  have hjhigh : (j : ℝ) ≤ 2 := by
    exact_mod_cast (show j ≤ (2 : ℤ) by omega)
  have hyR : (y : ℝ)^2 = (m : ℝ) * (n : ℝ)^2 - 2 * (n : ℝ) + (j : ℝ) := by
    exact_mod_cast hy
  have hdiff : z^2 - (y : ℝ)^2 = 2 * (n : ℝ) - (j : ℝ) := by
    linarith only [hz2, hyR]
  have hy_le : (y : ℝ) ≤ z := by
    by_contra! hlt
    have hp := mul_pos (sub_pos.mpr hlt) (show 0 < (y : ℝ) + z by
      linarith only [hy0, hz0, hlt])
    nlinarith only [hp, hdiff, hnR, hjhigh]
  have hy_lt : (y : ℝ) < z := by
    by_contra! hge
    have hEq := le_antisymm hy_le hge
    rw [hEq] at hdiff
    have hjN : j = 2 * (n : ℤ) := by
      exact_mod_cast (show (j : ℝ) = 2 * (n : ℝ) by linarith only [hdiff])
    have hn1 : n = 1 := by omega
    have hj2 : j = 2 := by omega
    rw [hn1, hj2] at hy
    have hmy : (m : ℤ) = (y : ℤ)^2 := by
      norm_num at hy
      linarith only [hy]
    exact hns y (by exact_mod_cast hmy)
  have hd1 : z - (y : ℝ) < 1 := by
    by_contra! h
    have hyb : (y : ℝ) ≤ z - 1 := by linarith only [h]
    have hz11 : 0 ≤ z - 1 := by linarith only [hz_gt_n, hnR]
    have hmuls : (y : ℝ) * (y : ℝ) ≤ (z - 1) * (z - 1) :=
      mul_le_mul hyb hyb hy0 hz11
    nlinarith only [hmuls, hdiff, hjlow, hz_gt_n]
  have hk : ⌊z⌋ = (y : ℤ) := by
    apply Int.floor_eq_iff.mpr
    push_cast
    exact ⟨hy_le, by linarith only [hd1]⟩
  have hδpos : 0 < z - (y : ℝ) := sub_pos.mpr hy_lt
  have hδsqpos : 0 < (z - (y : ℝ))^2 := pow_pos hδpos 2
  have hδsq : (z - (y : ℝ))^2 < 1 := by
    nlinarith only [mul_pos (sub_pos.mpr hd1)
      (show 0 < 1 + (z - (y : ℝ)) by linarith only [hδpos])]
  have herror :
      2 * (z * (y : ℝ) - ((m : ℝ) * (n : ℝ)^2 - (n : ℝ))) =
        (j : ℝ) - (z - (y : ℝ))^2 := by
    nlinarith only [hyR, hz2]
  have hf : ⌊z * (y : ℝ)⌋ = (m : ℤ) * (n : ℤ)^2 - (n : ℤ) := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor
    · linarith only [herror, hjlow, hδsq]
    · linarith only [herror, hjhigh, hδsqpos]
  refine ⟨?_, hk⟩
  change (m : ℤ) * (n : ℤ)^2 = (n : ℤ) + ⌊z * ((⌊z⌋ : ℤ) : ℝ)⌋
  rw [hk]
  push_cast
  rw [hf]
  ring

theorem floor_of_square {m n : ℕ} (hm : 2 ≤ m) (hn : 0 < n)
    (hns : ∀ q : ℕ, m ≠ q^2) (h : SquareSol m n) :
    FloorSol m n := by
  obtain ⟨y, j, hj, hy⟩ := h
  exact (floor_and_innerFloor_of_square hm hn hns hj hy).1

theorem floor_iff_square {m n : ℕ} (hm : 2 ≤ m) (hn : 0 < n)
    (hns : ∀ q : ℕ, m ≠ q^2) :
    FloorSol m n ↔ SquareSol m n :=
  ⟨square_of_floor hn, floor_of_square hm hn hns⟩

theorem square_eq_iff_pell_eq {m n y : ℕ} {j : ℤ} (hm : 0 < m) :
    (y : ℤ)^2 = (m : ℤ) * (n : ℤ)^2 - 2 * (n : ℤ) + j ↔
      ((m : ℤ) * (n : ℤ) - 1)^2 - (m : ℤ) * (y : ℤ)^2 = 1 - (m : ℤ) * j := by
  constructor
  · intro he
    rw [he]
    ring
  · intro he
    have hp : (m : ℤ) *
        ((y : ℤ)^2 - ((m : ℤ) * (n : ℤ)^2 - 2 * (n : ℤ) + j)) = 0 := by
      nlinarith only [he]
    have hm' : (m : ℤ) ≠ 0 := by
      exact_mod_cast (show m ≠ 0 by omega)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left hm')

theorem square_iff_floorPell {m n : ℕ} (hm : 0 < m) :
    SquareSol m n ↔ FloorPellSol m n := by
  constructor
  · rintro ⟨y, j, hj, he⟩
    exact ⟨y, j, hj, (square_eq_iff_pell_eq hm).mp he⟩
  · rintro ⟨y, j, hj, he⟩
    exact ⟨y, j, hj, (square_eq_iff_pell_eq hm).mpr he⟩

theorem floor_iff_pell {m n : ℕ} (hm : 2 ≤ m) (hn : 0 < n)
    (hns : ∀ q : ℕ, m ≠ q^2) :
    FloorSol m n ↔ FloorPellSol m n :=
  (floor_iff_square hm hn hns).trans (square_iff_floorPell (by omega))

end A081097
