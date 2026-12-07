import A081097.Orders
import A081097.Certificates
import Mathlib.Data.Real.Basic

namespace A081097.RealOrders

open scoped BigOperators
open Matrix

/-! Real eventual constant-coefficient lower bounds from finite integer Hankel
certificates. The modular matrix witness proves a real determinant is nonzero;
the backwards step makes it enough to check the original, finite window. -/

def HasHomogeneousRecurrence (a : ℕ → ℝ) (d : ℕ) : Prop :=
  ∃ c : Fin d → ℝ, ∀ n, a (n+d) = ∑ i, c i * a (n+i)

def HasEventuallyAffineRecurrence (a : ℕ → ℝ) (d : ℕ) : Prop :=
  ∃ (c : Fin d → ℝ) (b : ℝ) (N : ℕ), ∀ n, N ≤ n →
    a (n+d) = b + ∑ i, c i * a (n+i)

def HasEventuallyHomogeneousRecurrence (a : ℕ → ℝ) (d : ℕ) : Prop :=
  ∃ (c : Fin d → ℝ) (N : ℕ), ∀ n, N ≤ n →
    a (n+d) = ∑ i, c i * a (n+i)

def difference (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  a (n+1) - a n

/-- The coefficient of the oldest value is nonzero. -/
def HasReversibleRecurrence (a : ℕ → ℝ) : Prop :=
  ∃ (r : ℕ) (c : Fin (r+1) → ℝ), c 0 ≠ 0 ∧
    ∀ n, a (n+(r+1)) = ∑ i, c i * a (n+i)

private def defect {d : ℕ} (a : ℕ → ℝ) (c : Fin d → ℝ) (n : ℕ) : ℝ :=
  a (n+d) - ∑ i, c i * a (n+i)

private theorem defect_difference (a : ℕ → ℝ) {d : ℕ} (c : Fin d → ℝ) (n : ℕ) :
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

private theorem constant_of_step_eq {f : ℕ → ℝ} {N : ℕ}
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
    (a : ℕ → ℝ) (d : ℕ) :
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

private theorem defect_reversible {a : ℕ → ℝ} {r d : ℕ}
    (w : Fin (r+1) → ℝ) (c : Fin d → ℝ)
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

private theorem zero_of_eventually_zero {a : ℕ → ℝ}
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

theorem eventuallyHomogeneous_iff_of_reversible {a : ℕ → ℝ} {d : ℕ}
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

theorem eventuallyHomogeneous_iff_of_reversible_difference {a : ℕ → ℝ} {d : ℕ}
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

theorem difference_reversible_of_affine {a : ℕ → ℝ} {r : ℕ}
    {c : Fin (r+1) → ℝ} {b : ℝ} (hc : c 0 ≠ 0)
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
theorem affineCoefficients_of_two_lag {a : ℕ → ℝ} {r s : ℕ}
    (hs : 0 < s) (hsr : s < r+1) (K b : ℝ)
    (h : ∀ n, a (n+(r+1)) = K * a (n+s) - a n + b) :
    ∃ c : Fin (r+1) → ℝ, c 0 ≠ 0 ∧
      (∀ n, a (n+(r+1)) = b + ∑ i, c i * a (n+i)) := by
  let j : Fin (r+1) := ⟨s,hsr⟩
  have hj : (0 : Fin (r+1)) ≠ j := by
    intro heq
    have hv := congrArg Fin.val heq
    simp [j] at hv
    omega
  let c : Fin (r+1) → ℝ := fun i =>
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
    have h₀ : (∑ i : Fin (r+1), (if i=0 then (-1 : ℝ) else 0) *
        a (n+(i : ℕ))) = -a n := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro i hi hi0
        simp [hi0]
      · simp
    simp only [c, add_mul, Finset.sum_add_distrib]
    rw [h₁,h₀,h n]
    ring

theorem reversible_difference_of_two_lag {a : ℕ → ℝ} {r s : ℕ}
    (hs : 0 < s) (hsr : s < r+1) (K b : ℝ)
    (h : ∀ n, a (n+(r+1)) = K * a (n+s) - a n + b) :
    HasReversibleRecurrence (difference a) := by
  obtain ⟨c,hc,ha⟩ := affineCoefficients_of_two_lag hs hsr K b h
  exact difference_reversible_of_affine hc ha

def HankelWitness (a : ℕ → ℝ) (s : ℕ) : Prop :=
  ∀ c : Fin s → ℝ, (∀ n : Fin s, ∑ i, c i * a ((n : ℕ) + (i : ℕ)) = 0) →
    ∀ i, c i = 0

theorem hankelWitness_of_det_ne_zero {a : ℕ → ℝ} {s : ℕ}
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
    HankelWitness (fun n => (a n : ℝ)) s := by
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
  have hq := (Int.castRingHom ℝ).map_det (hankelMatrix a s)
  have hx : ((hankelMatrix a s).det : ℝ) = 0 := hq.trans hh
  exact_mod_cast hx

theorem homogeneousRecurrence_succ {a : ℕ → ℝ} {d : ℕ}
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

theorem homogeneousRecurrence_mono {a : ℕ → ℝ} {d s : ℕ}
    (h : HasHomogeneousRecurrence a d) (hs : d ≤ s) :
    HasHomogeneousRecurrence a s := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hs
  induction k with
  | zero => simpa using h
  | succ k ih => exact homogeneousRecurrence_succ (ih (by omega))

theorem hankelWitness_no_smallRecurrence {a : ℕ → ℝ} {s d : ℕ}
    (hw : HankelWitness a s) (hds : d < s) :
    ¬ HasHomogeneousRecurrence a d := by
  intro h
  cases s with
  | zero => omega
  | succ k =>
    obtain ⟨c,hc⟩ := homogeneousRecurrence_mono h (show d ≤ k by omega)
    let C : Fin (k+1) → ℝ := Fin.snoc c (-1)
    have hz : ∀ n : Fin (k+1), ∑ i, C i * a ((n : ℕ)+(i : ℕ)) = 0 := by
      intro n
      rw [Fin.sum_univ_castSucc]
      simp only [C, Fin.snoc_castSucc, Fin.snoc_last, Fin.coe_castSucc, Fin.val_last]
      rw [hc (n : ℕ)]
      ring
    have he := hw C hz (Fin.last k)
    simp [C] at he


/-- A stride and two modular inverses certify lower bounds against arbitrary real
constant coefficients, even when the recurrence is imposed only eventually. -/
theorem no_small_orders_of_mod_leftInverse_and_stride
    {a : ℕ → ℤ} {r p : ℕ} [Nontrivial (ZMod p)] (hr : 0 < r)
    (K b : ℤ) (h : ∀ n, a (n+2*r) = K * a (n+r) - a n + b)
    (CΔ : Matrix (Fin (2*r)) (Fin (2*r)) (ZMod p))
    (C : Matrix (Fin (2*r+1)) (Fin (2*r+1)) (ZMod p))
    (hCΔ : CΔ * hankelMatrix (fun n => ((a (n+1)-a n : ℤ) : ZMod p)) (2*r) = 1)
    (hC : C * hankelMatrix (fun n => (a n : ZMod p)) (2*r+1) = 1) :
    let A : ℕ → ℝ := fun n => (a n : ℝ)
    (∀ d < 2*r, ¬ HasEventuallyAffineRecurrence A d) ∧
      (∀ d < 2*r+1, ¬ HasEventuallyHomogeneousRecurrence A d) := by
  let A : ℕ → ℝ := fun n => (a n : ℝ)
  let k := 2*r-1
  have hk : k+1 = 2*r := by dsimp [k]; omega
  have hkin : r < k+1 := by rw [hk]; omega
  have hA : ∀ n, A (n+(k+1)) = (K : ℝ) * A (n+r) - A n + (b : ℝ) := by
    intro n
    rw [hk]
    dsimp [A]
    exact_mod_cast h n
  have hrev := reversible_difference_of_two_lag hr hkin (K : ℝ) (b : ℝ) hA
  have hD : HankelWitness (difference A) (2*r) := by
    have hh := hankelWitness_of_mod_leftInverse (a := fun n => a (n+1)-a n) CΔ hCΔ
    simpa [difference,A] using hh
  have hH : HankelWitness A (2*r+1) :=
    hankelWitness_of_mod_leftInverse C hC
  constructor
  · intro d hd hh
    apply hankelWitness_no_smallRecurrence hD hd
    exact (eventuallyHomogeneous_iff_of_reversible hrev).mp
      ((eventuallyAffine_iff_eventuallyHomogeneous_difference A d).mp hh)
  · intro d hd hh
    apply hankelWitness_no_smallRecurrence hH hd
    exact (eventuallyHomogeneous_iff_of_reversible_difference hrev).mp hh

local instance : Fact (1 < (101 : ℕ)) := ⟨by decide⟩

private theorem seq2_lower :
    (∀ d < 2, ¬ HasEventuallyAffineRecurrence (fun n => (Cert.seq2 n : ℝ)) d) ∧
    (∀ d < 3, ¬ HasEventuallyHomogeneousRecurrence (fun n => (Cert.seq2 n : ℝ)) d) := by
  refine no_small_orders_of_mod_leftInverse_and_stride (a := Cert.seq2) (r := 1)
    (p := 101) (by decide) 6 (-2) ?_
    (Cert.modMatrix 2 Cert.invDiff2) (Cert.modMatrix 3 Cert.invSeq2)
    Cert.invDiff2_matrix Cert.invSeq2_matrix
  intro n
  simpa [sub_eq_add_neg] using Cert.seq2_shift n

private theorem seq5_lower :
    (∀ d < 8, ¬ HasEventuallyAffineRecurrence (fun n => (Cert.seq5 n : ℝ)) d) ∧
    (∀ d < 9, ¬ HasEventuallyHomogeneousRecurrence (fun n => (Cert.seq5 n : ℝ)) d) := by
  refine no_small_orders_of_mod_leftInverse_and_stride (a := Cert.seq5) (r := 4)
    (p := 101) (by decide) 322 (-64) ?_
    (Cert.modMatrix 8 Cert.invDiff5) (Cert.modMatrix 9 Cert.invSeq5)
    Cert.invDiff5_matrix Cert.invSeq5_matrix
  intro n
  simpa [sub_eq_add_neg] using Cert.seq5_shift n

private theorem seq13_lower :
    (∀ d < 14, ¬ HasEventuallyAffineRecurrence (fun n => (Cert.seq13 n : ℝ)) d) ∧
    (∀ d < 15, ¬ HasEventuallyHomogeneousRecurrence (fun n => (Cert.seq13 n : ℝ)) d) := by
  refine no_small_orders_of_mod_leftInverse_and_stride (a := Cert.seq13) (r := 7)
    (p := 101) (by decide) 1684802 (-129600) ?_
    (Cert.modMatrix 14 Cert.invDiff13) (Cert.modMatrix 15 Cert.invSeq13)
    Cert.invDiff13_matrix Cert.invSeq13_matrix
  intro n
  simpa [sub_eq_add_neg] using Cert.seq13_shift n

theorem seq2_no_small_affine {d : ℕ} (hd : d < 2) :
    ¬ HasEventuallyAffineRecurrence (fun n => (Cert.seq2 n : ℝ)) d :=
  seq2_lower.1 d hd

theorem seq2_no_small_homogeneous {d : ℕ} (hd : d < 3) :
    ¬ HasEventuallyHomogeneousRecurrence (fun n => (Cert.seq2 n : ℝ)) d :=
  seq2_lower.2 d hd

theorem seq5_no_small_affine {d : ℕ} (hd : d < 8) :
    ¬ HasEventuallyAffineRecurrence (fun n => (Cert.seq5 n : ℝ)) d :=
  seq5_lower.1 d hd

theorem seq5_no_small_homogeneous {d : ℕ} (hd : d < 9) :
    ¬ HasEventuallyHomogeneousRecurrence (fun n => (Cert.seq5 n : ℝ)) d :=
  seq5_lower.2 d hd

theorem seq13_no_small_affine {d : ℕ} (hd : d < 14) :
    ¬ HasEventuallyAffineRecurrence (fun n => (Cert.seq13 n : ℝ)) d :=
  seq13_lower.1 d hd

theorem seq13_no_small_homogeneous {d : ℕ} (hd : d < 15) :
    ¬ HasEventuallyHomogeneousRecurrence (fun n => (Cert.seq13 n : ℝ)) d :=
  seq13_lower.2 d hd

end A081097.RealOrders
