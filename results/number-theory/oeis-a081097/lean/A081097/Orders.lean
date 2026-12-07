import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace A081097

open scoped BigOperators
open Matrix

/-- A constant-coefficient recurrence of lag at most `d`, with an affine term. -/
def HasAffineRecurrence (a : ℕ → ℚ) (d : ℕ) : Prop :=
  ∃ (c : Fin d → ℚ) (b : ℚ), ∀ n, a (n+d) = b + ∑ i, c i * a (n+i)

/-- A homogeneous constant-coefficient recurrence of lag at most `d`. -/
def HasHomogeneousRecurrence (a : ℕ → ℚ) (d : ℕ) : Prop :=
  ∃ c : Fin d → ℚ, ∀ n, a (n+d) = ∑ i, c i * a (n+i)

def HasEventuallyAffineRecurrence (a : ℕ → ℚ) (d : ℕ) : Prop :=
  ∃ (c : Fin d → ℚ) (b : ℚ) (N : ℕ), ∀ n, N ≤ n →
    a (n+d) = b + ∑ i, c i * a (n+i)

def HasEventuallyHomogeneousRecurrence (a : ℕ → ℚ) (d : ℕ) : Prop :=
  ∃ (c : Fin d → ℚ) (N : ℕ), ∀ n, N ≤ n →
    a (n+d) = ∑ i, c i * a (n+i)

def difference (a : ℕ → ℚ) (n : ℕ) : ℚ :=
  a (n+1) - a n

/-- The coefficient of the oldest value is nonzero. -/
def HasReversibleRecurrence (a : ℕ → ℚ) : Prop :=
  ∃ (r : ℕ) (c : Fin (r+1) → ℚ), c 0 ≠ 0 ∧
    ∀ n, a (n+(r+1)) = ∑ i, c i * a (n+i)

private def defect {d : ℕ} (a : ℕ → ℚ) (c : Fin d → ℚ) (n : ℕ) : ℚ :=
  a (n+d) - ∑ i, c i * a (n+i)

private theorem defect_difference (a : ℕ → ℚ) {d : ℕ} (c : Fin d → ℚ) (n : ℕ) :
    defect (difference a) c n = defect a c (n+1) - defect a c n := by
  simp only [defect, difference, mul_sub, Finset.sum_sub_distrib]
  rw [show n + d + 1 = n + 1 + d by omega]
  have h : (∑ i : Fin d, c i * a (n + (i : ℕ) + 1)) =
      ∑ i : Fin d, c i * a (n + 1 + (i : ℕ)) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [show n + (i : ℕ) + 1 = n + 1 + (i : ℕ) by omega]
  rw [h]
  ring

private theorem constant_of_step_eq {f : ℕ → ℚ} {N : ℕ}
    (hf : ∀ n, N ≤ n → f (n+1) = f n) :
    ∀ n, N ≤ n → f n = f N := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show N + (k+1) = (N+k)+1 by omega, hf (N+k) (by omega)]
    exact ih (by omega)

theorem eventuallyAffine_iff_eventuallyHomogeneous_difference
    (a : ℕ → ℚ) (d : ℕ) :
    HasEventuallyAffineRecurrence a d ↔
      HasEventuallyHomogeneousRecurrence (difference a) d := by
  constructor
  · rintro ⟨c,b,N,h⟩
    refine ⟨c,N,?_⟩
    intro n hn
    apply sub_eq_zero.mp
    change defect (difference a) c n = 0
    rw [defect_difference]
    unfold defect
    rw [h (n+1) (by omega), h n hn]
    ring
  · rintro ⟨c,N,h⟩
    refine ⟨c,defect a c N,N,?_⟩
    have hc : ∀ n, N ≤ n → defect a c (n+1) = defect a c n := by
      intro n hn
      apply sub_eq_zero.mp
      rw [← defect_difference]
      exact sub_eq_zero.mpr (h n hn)
    intro n hn
    exact sub_eq_iff_eq_add.mp (constant_of_step_eq hc n hn)

theorem affine_iff_homogeneous_difference (a : ℕ → ℚ) (d : ℕ) :
    HasAffineRecurrence a d ↔ HasHomogeneousRecurrence (difference a) d := by
  constructor
  · rintro ⟨c,b,h⟩
    refine ⟨c,?_⟩
    intro n
    apply sub_eq_zero.mp
    change defect (difference a) c n = 0
    rw [defect_difference]
    unfold defect
    rw [h (n+1), h n]
    ring
  · rintro ⟨c,h⟩
    refine ⟨c,defect a c 0,?_⟩
    have hc : ∀ n, 0 ≤ n → defect a c (n+1) = defect a c n := by
      intro n hn
      apply sub_eq_zero.mp
      rw [← defect_difference]
      exact sub_eq_zero.mpr (h n)
    intro n
    exact sub_eq_iff_eq_add.mp (constant_of_step_eq hc n (Nat.zero_le n))

private theorem defect_reversible {a : ℕ → ℚ} {r d : ℕ}
    (w : Fin (r+1) → ℚ) (c : Fin d → ℚ)
    (ha : ∀ n, a (n+(r+1)) = ∑ i, w i * a (n+i)) :
    ∀ n, defect a c (n+(r+1)) = ∑ i, w i * defect a c (n+i) := by
  intro n
  simp only [defect, mul_sub, Finset.sum_sub_distrib]
  rw [show n + (r+1) + d = n+d+(r+1) by omega, ha (n+d)]
  have h₁ : (∑ i : Fin (r+1), w i * a (n+d+(i : ℕ))) =
      ∑ i : Fin (r+1), w i * a (n+(i : ℕ)+d) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [show n+d+(i : ℕ) = n+(i : ℕ)+d by omega]
  rw [h₁]
  congr 1
  calc
    (∑ j : Fin d, c j * a (n+(r+1)+(j : ℕ))) =
        ∑ j : Fin d, ∑ i : Fin (r+1), c j * (w i * a (n+(j : ℕ)+(i : ℕ))) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [show n+(r+1)+(j : ℕ) = n+(j : ℕ)+(r+1) by omega,
        ha (n+(j : ℕ)), Finset.mul_sum]
    _ = ∑ i : Fin (r+1), ∑ j : Fin d, c j * (w i * a (n+(j : ℕ)+(i : ℕ))) :=
      Finset.sum_comm
    _ = ∑ i : Fin (r+1), w i * ∑ j : Fin d, c j * a (n+(i : ℕ)+(j : ℕ)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [show n+(j : ℕ)+(i : ℕ) = n+(i : ℕ)+(j : ℕ) by omega]
      ring

private theorem zero_of_eventually_zero {a : ℕ → ℚ}
    (ha : HasReversibleRecurrence a) (N : ℕ)
    (hz : ∀ n, N ≤ n → a n = 0) :
    ∀ n, a n = 0 := by
  obtain ⟨r,w,hw,ha⟩ := ha
  revert hz
  induction N with
  | zero =>
    intro hz n
    exact hz n (Nat.zero_le n)
  | succ N ih =>
    intro hz
    apply ih
    intro n hn
    by_cases h : n = N
    · subst n
      have hr := ha N
      rw [hz (N+(r+1)) (by omega), Fin.sum_univ_succ] at hr
      have he : ∑ i : Fin r, w i.succ * a (N + (i.succ : ℕ)) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        rw [hz _ (by simp)]
        ring
      rw [he, add_zero] at hr
      have hh : w 0 * a N = 0 := by simpa using hr.symm
      exact (mul_eq_zero.mp hh).resolve_left hw
    · exact hz n (by omega)

theorem eventuallyHomogeneous_iff_of_reversible {a : ℕ → ℚ} {d : ℕ}
    (ha : HasReversibleRecurrence a) :
    HasEventuallyHomogeneousRecurrence a d ↔ HasHomogeneousRecurrence a d := by
  constructor
  · rintro ⟨c,N,h⟩
    have hr : HasReversibleRecurrence (defect a c) := by
      obtain ⟨r,w,hw,hs⟩ := ha
      exact ⟨r,w,hw,defect_reversible w c hs⟩
    have hz : ∀ n, N ≤ n → defect a c n = 0 :=
      fun n hn => sub_eq_zero.mpr (h n hn)
    exact ⟨c,fun n => sub_eq_zero.mp (zero_of_eventually_zero hr N hz n)⟩
  · rintro ⟨c,h⟩
    exact ⟨c,0,fun n _ => h n⟩

theorem eventuallyAffine_iff_of_reversible_difference {a : ℕ → ℚ} {d : ℕ}
    (ha : HasReversibleRecurrence (difference a)) :
    HasEventuallyAffineRecurrence a d ↔ HasAffineRecurrence a d :=
  (eventuallyAffine_iff_eventuallyHomogeneous_difference a d).trans
    ((eventuallyHomogeneous_iff_of_reversible ha).trans
      (affine_iff_homogeneous_difference a d).symm)

theorem eventuallyHomogeneous_iff_of_reversible_difference {a : ℕ → ℚ} {d : ℕ}
    (ha : HasReversibleRecurrence (difference a)) :
    HasEventuallyHomogeneousRecurrence a d ↔ HasHomogeneousRecurrence a d := by
  constructor
  · rintro ⟨c,N,h⟩
    have hc : ∀ n, N ≤ n → defect (difference a) c n = 0 := by
      intro n hn
      rw [defect_difference]
      unfold defect
      rw [h (n+1) (by omega), h n hn]
      ring
    have hd : HasReversibleRecurrence (defect (difference a) c) := by
      obtain ⟨r,w,hw,hs⟩ := ha
      exact ⟨r,w,hw,defect_reversible w c hs⟩
    have hs : ∀ n, 0 ≤ n → defect a c (n+1) = defect a c n := by
      intro n _
      apply sub_eq_zero.mp
      rw [← defect_difference]
      exact zero_of_eventually_zero hd N hc n
    have hz : defect a c 0 = 0 := by
      rw [← constant_of_step_eq hs N (Nat.zero_le N)]
      exact sub_eq_zero.mpr (h N le_rfl)
    refine ⟨c,?_⟩
    intro n
    exact sub_eq_zero.mp ((constant_of_step_eq hs n (Nat.zero_le n)).trans hz)
  · rintro ⟨c,h⟩
    exact ⟨c,0,fun n _ => h n⟩

theorem difference_reversible_of_affine {a : ℕ → ℚ} {r : ℕ}
    {c : Fin (r+1) → ℚ} {b : ℚ} (hc : c 0 ≠ 0)
    (h : ∀ n, a (n+(r+1)) = b + ∑ i, c i * a (n+i)) :
    HasReversibleRecurrence (difference a) := by
  refine ⟨r,c,hc,?_⟩
  intro n
  apply sub_eq_zero.mp
  change defect (difference a) c n = 0
  rw [defect_difference]
  unfold defect
  rw [h (n+1), h n]
  ring

/-- Convenient interface for the two nonzero coefficients of Pell interleavings. -/
theorem affineCoefficients_of_two_lag {a : ℕ → ℚ} {r s : ℕ}
    (hs : 0 < s) (hsr : s < r+1) (K b : ℚ)
    (h : ∀ n, a (n+(r+1)) = K * a (n+s) - a n + b) :
    ∃ c : Fin (r+1) → ℚ, c 0 ≠ 0 ∧
      (∀ n, a (n+(r+1)) = b + ∑ i, c i * a (n+i)) := by
  let j : Fin (r+1) := ⟨s,hsr⟩
  have hj : (0 : Fin (r+1)) ≠ j := by
    intro heq
    have hv := congrArg Fin.val heq
    simp [j] at hv
    omega
  let c : Fin (r+1) → ℚ := fun i =>
    (if i=j then K else 0) + (if i=0 then -1 else 0)
  refine ⟨c,?_,?_⟩
  · simp [c,hj]
  · intro n
    have h₁ : (∑ i : Fin (r+1), (if i=j then K else 0) *
        a (n+(i : ℕ))) = K * a (n+s) := by
      rw [Finset.sum_eq_single j]
      · simp [j]
      · intro i hi hij
        simp [hij]
      · simp
    have h₀ : (∑ i : Fin (r+1), (if i=0 then (-1 : ℚ) else 0) *
        a (n+(i : ℕ))) = -a n := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro i hi hi0
        simp [hi0]
      · simp
    simp only [c, add_mul, Finset.sum_add_distrib]
    rw [h₁,h₀,h n]
    ring

theorem reversible_difference_of_two_lag {a : ℕ → ℚ} {r s : ℕ}
    (hs : 0 < s) (hsr : s < r+1) (K b : ℚ)
    (h : ∀ n, a (n+(r+1)) = K * a (n+s) - a n + b) :
    HasReversibleRecurrence (difference a) := by
  obtain ⟨c,hc,ha⟩ := affineCoefficients_of_two_lag hs hsr K b h
  exact difference_reversible_of_affine hc ha

def HankelWitness (a : ℕ → ℚ) (s : ℕ) : Prop :=
  ∀ c : Fin s → ℚ, (∀ n : Fin s, ∑ i, c i * a ((n : ℕ) + (i : ℕ)) = 0) →
    ∀ i, c i = 0

def hankelMatrix {R : Type*} (a : ℕ → R) (s : ℕ) :
    Matrix (Fin s) (Fin s) R :=
  Matrix.of (fun i j => a ((i : ℕ)+(j : ℕ)))

theorem hankelWitness_of_det_ne_zero {a : ℕ → ℚ} {s : ℕ}
    (h : (hankelMatrix a s).det ≠ 0) :
    HankelWitness a s := by
  intro c hc i
  have hzero : (hankelMatrix a s) *ᵥ c = 0 := by
    funext j
    simpa [hankelMatrix, Matrix.mulVec, dotProduct, mul_comm] using hc j
  have hcz : c = 0 := by
    by_contra hh
    exact h (Matrix.exists_mulVec_eq_zero_iff.mp ⟨c,hh,hzero⟩)
  simpa using congrFun hcz i

/-- A left inverse modulo one chosen modulus certifies a rational Hankel witness.
    No primality hypothesis is necessary. -/
theorem hankelWitness_of_mod_leftInverse {a : ℕ → ℤ} {s p : ℕ} [Nontrivial (ZMod p)]
    (C : Matrix (Fin s) (Fin s) (ZMod p))
    (hC : C * hankelMatrix (fun n => (a n : ZMod p)) s = 1) :
    HankelWitness (fun n => (a n : ℚ)) s := by
  have hm : (hankelMatrix (fun n => (a n : ZMod p)) s).det ≠ 0 := by
    intro hz
    have hh := congrArg Matrix.det hC
    rw [Matrix.det_mul, hz, mul_zero, Matrix.det_one] at hh
    exact zero_ne_one hh
  have hz : (hankelMatrix a s).det ≠ 0 := by
    intro hx
    apply hm
    have hh := (Int.castRingHom (ZMod p)).map_det (hankelMatrix a s)
    rw [hx, map_zero] at hh
    exact hh.symm
  apply hankelWitness_of_det_ne_zero
  intro hh
  apply hz
  have hq := (Int.castRingHom ℚ).map_det (hankelMatrix a s)
  have hx : ((hankelMatrix a s).det : ℚ) = 0 := hq.trans hh
  exact_mod_cast hx

theorem hankelWitness_of_leftInverse {a : ℕ → ℚ} {s : ℕ}
    (C : Fin s → Fin s → ℚ)
    (hC : ∀ (i j : Fin s), (∑ k : Fin s, C i k * a ((k : ℕ) + (j : ℕ))) =
      if i=j then 1 else 0) :
    HankelWitness a s := by
  intro c hc i
  calc
    c i = ∑ j : Fin s, c j * (if i=j then 1 else 0) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j hj hji
        simp [Ne.symm hji]
      · simp
    _ = ∑ j : Fin s, c j *
        ∑ k : Fin s, C i k * a ((k : ℕ)+(j : ℕ)) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hC]
    _ = ∑ k : Fin s, C i k * ∑ j : Fin s, c j * a ((k : ℕ)+(j : ℕ)) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      congr 1
      ext k
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = 0 := by simp [hc]

theorem homogeneousRecurrence_succ {a : ℕ → ℚ} {d : ℕ}
    (h : HasHomogeneousRecurrence a d) :
    HasHomogeneousRecurrence a (d+1) := by
  obtain ⟨c,hc⟩ := h
  refine ⟨Fin.cases 0 c,?_⟩
  intro n
  rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero, zero_mul, zero_add, Fin.cases_succ, Fin.val_succ]
  rw [show n+(d+1) = n+1+d by omega, hc (n+1)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [show n+1+(i : ℕ) = n+((i : ℕ)+1) by omega]

theorem homogeneousRecurrence_succ_of_affineRecurrence {a : ℕ → ℚ} {d : ℕ}
    (h : HasAffineRecurrence a d) :
    HasHomogeneousRecurrence a (d+1) := by
  obtain ⟨c,hc⟩ := (affine_iff_homogeneous_difference a d).mp h
  let u : Fin (d+1) → ℚ := Fin.snoc (fun i => -c i) 1
  let v : Fin (d+1) → ℚ := Fin.cases 0 c
  refine ⟨fun i => u i + v i,?_⟩
  intro n
  simp only [add_mul, Finset.sum_add_distrib]
  have hu : (∑ i : Fin (d+1), u i * a (n+(i : ℕ))) =
      -(∑ i : Fin d, c i * a (n+(i : ℕ))) + a (n+d) := by
    rw [Fin.sum_univ_castSucc]
    simp [u, Finset.sum_neg_distrib]
  have hv : (∑ i : Fin (d+1), v i * a (n+(i : ℕ))) =
      ∑ i : Fin d, c i * a (n+(i : ℕ)+1) := by
    rw [Fin.sum_univ_succ]
    simp [v, Nat.add_assoc]
  rw [hu,hv]
  have hh := hc n
  simp only [difference, mul_sub, Finset.sum_sub_distrib] at hh
  rw [show n+d+1 = n+(d+1) by omega] at hh
  linarith

theorem homogeneousRecurrence_mono {a : ℕ → ℚ} {d s : ℕ}
    (h : HasHomogeneousRecurrence a d) (hs : d ≤ s) :
    HasHomogeneousRecurrence a s := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hs
  induction k with
  | zero => simpa using h
  | succ k ih => exact homogeneousRecurrence_succ (ih (by omega))

theorem hankelWitness_no_smallRecurrence {a : ℕ → ℚ} {s d : ℕ}
    (hw : HankelWitness a s) (hds : d < s) :
    ¬ HasHomogeneousRecurrence a d := by
  intro h
  cases s with
  | zero => omega
  | succ k =>
    obtain ⟨c,hc⟩ := homogeneousRecurrence_mono h (show d ≤ k by omega)
    let C : Fin (k+1) → ℚ := Fin.snoc c (-1)
    have hz : ∀ n : Fin (k+1), ∑ i, C i * a ((n : ℕ)+(i : ℕ)) = 0 := by
      intro n
      rw [Fin.sum_univ_castSucc]
      simp only [C, Fin.snoc_castSucc, Fin.snoc_last, Fin.coe_castSucc, Fin.val_last]
      rw [hc (n : ℕ)]
      ring
    have he := hw C hz (Fin.last k)
    simp [C] at he

theorem hankelWitness_no_smallAffineRecurrence {a : ℕ → ℚ} {s d : ℕ}
    (hw : HankelWitness (difference a) s) (hds : d < s) :
    ¬ HasAffineRecurrence a d :=
  fun h => hankelWitness_no_smallRecurrence hw hds
    ((affine_iff_homogeneous_difference a d).mp h)

theorem hankelWitness_no_smallEventuallyAffineRecurrence {a : ℕ → ℚ} {s d : ℕ}
    (hr : HasReversibleRecurrence (difference a))
    (hw : HankelWitness (difference a) s) (hds : d < s) :
    ¬ HasEventuallyAffineRecurrence a d :=
  fun h => hankelWitness_no_smallAffineRecurrence hw hds
    ((eventuallyAffine_iff_of_reversible_difference hr).mp h)

theorem hankelWitness_no_smallEventuallyHomogeneousRecurrence {a : ℕ → ℚ} {s d : ℕ}
    (hr : HasReversibleRecurrence (difference a))
    (hw : HankelWitness a s) (hds : d < s) :
    ¬ HasEventuallyHomogeneousRecurrence a d :=
  fun h => hankelWitness_no_smallRecurrence hw hds
    ((eventuallyHomogeneous_iff_of_reversible_difference hr).mp h)

/-- A sparse affine recurrence plus two finite certificates prove the exact minimum
    constant-coefficient orders, including when the challenger's recurrence can begin late. -/
theorem orders_of_mod_leftInverse_and_stride
    {a : ℕ → ℤ} {r p : ℕ} [Nontrivial (ZMod p)] (hr : 0 < r)
    (K b : ℤ) (h : ∀ n, a (n+2*r) = K * a (n+r) - a n + b)
    (CΔ : Matrix (Fin (2*r)) (Fin (2*r)) (ZMod p))
    (C : Matrix (Fin (2*r+1)) (Fin (2*r+1)) (ZMod p))
    (hCΔ : CΔ * hankelMatrix (fun n => ((a (n+1)-a n : ℤ) : ZMod p)) (2*r) = 1)
    (hC : C * hankelMatrix (fun n => (a n : ZMod p)) (2*r+1) = 1) :
    let A : ℕ → ℚ := fun n => (a n : ℚ)
    HasAffineRecurrence A (2*r) ∧ HasHomogeneousRecurrence A (2*r+1) ∧
      (∀ d < 2*r, ¬ HasEventuallyAffineRecurrence A d) ∧
      (∀ d < 2*r+1, ¬ HasEventuallyHomogeneousRecurrence A d) := by
  let A : ℕ → ℚ := fun n => (a n : ℚ)
  let k := 2*r-1
  have hk : k+1 = 2*r := by dsimp [k]; omega
  have hkin : r < k+1 := by rw [hk]; omega
  have hA : ∀ n, A (n+(k+1)) = (K : ℚ) * A (n+r) - A n + (b : ℚ) := by
    intro n
    rw [hk]
    dsimp [A]
    exact_mod_cast h n
  obtain ⟨c,hc,ha⟩ := affineCoefficients_of_two_lag hr hkin (K : ℚ) (b : ℚ) hA
  have hrev := difference_reversible_of_affine hc ha
  have hAf : HasAffineRecurrence A (2*r) := by
    rw [← hk]
    exact ⟨c,(b : ℚ),ha⟩
  have hD : HankelWitness (difference A) (2*r) := by
    have hh := hankelWitness_of_mod_leftInverse (a := fun n => a (n+1)-a n) CΔ hCΔ
    simpa [difference,A] using hh
  have hH : HankelWitness A (2*r+1) :=
    hankelWitness_of_mod_leftInverse C hC
  exact ⟨hAf, homogeneousRecurrence_succ_of_affineRecurrence hAf,
    fun d hd => hankelWitness_no_smallEventuallyAffineRecurrence hrev hD hd,
    fun d hd => hankelWitness_no_smallEventuallyHomogeneousRecurrence hrev hH hd⟩

end A081097
