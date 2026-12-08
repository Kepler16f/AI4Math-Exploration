import A081097.Phases
import A081097.Certificates
import A081097.SpecialRules
import A081097.SpecialSequences
import Mathlib.Data.Real.Sqrt

namespace A081097.IntegerMin

open scoped BigOperators

/-- An integer affine rule of at most the given lag, valid on a tail. The
specified period is positive and is not required to be the least period. -/
def EventuallyIntegerAffine (u : ℕ → ℤ) (d p : ℕ) : Prop :=
  ∃ (c : ℕ → Fin d → ℤ) (b : ℕ → ℤ) (N : ℕ),
    Function.Periodic c p ∧ Function.Periodic b p ∧
    ∀ n, N ≤ n → u n = b n + ∑ i : Fin d, c n i * u (n - (i.val + 1))

theorem eventually_of_all_time {u : ℕ → ℤ} {d p : ℕ}
    (h : Assembly.IntPeriodicAffine u d p) :
    EventuallyIntegerAffine u d p := by
  obtain ⟨c,b,hc,hb,he⟩ := h
  exact ⟨c,b,d,hc,hb,he⟩

/-- A single nonnegative-index parity obstruction on the Pell coordinates
rules out an eventual integer affine recurrence for every positive period.
Exponential rigidity transports the coordinate equation back to the
obstructing index, even when the purported recurrence starts later. -/
theorem no_eventual_of_odd_coordinate_difference
    {u : ℕ → ℤ} {P : ℕ → Cert.Pair} {m : ℤ} {R d n p : ℕ} {a b : ℤ}
    (hm : 0 < m) (hR : 0 < R) (hp : 0 < p)
    (hu : a^2 - m*b^2 = 1) (he : (1 : ℝ) < (a : ℝ) + Real.sqrt (m : ℝ) * (b : ℝ))
    (hX : ∀ j, (P (j+R)).1 = a * (P j).1 + m*b*(P j).2)
    (hY : ∀ j, (P (j+R)).2 = b * (P j).1 + a * (P j).2)
    (hU : ∀ j, m * u j = (P j).1 + 1)
    (hn : d ≤ n) (hbad : ¬ (2 : ℤ) ∣ (P n).1 - (P n).2)
    (hprev : ∀ i : Fin d, (2 : ℤ) ∣
      (P (n-(i.val+1))).1 - (P (n-(i.val+1))).2) :
    ¬ EventuallyIntegerAffine u d p := by
  rintro ⟨c,B,N,hcp,hbp,h⟩
  let X : ℕ → ℝ := fun j => (P j).1
  let Y : ℕ → ℝ := fun j => (P j).2
  let U : ℕ → ℝ := fun j => u j
  let s := Real.sqrt (m : ℝ)
  let e : ℝ := (a : ℝ) + s * (b : ℝ)
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hsr : 0 < s := Real.sqrt_pos.2 hmR
  have hsq : s^2 = (m : ℝ) := Real.sq_sqrt hmR.le
  have huR : (a : ℝ)^2 - (m : ℝ)*(b : ℝ)^2 = 1 := by exact_mod_cast hu
  have hXR (j : ℕ) : X (j+R) = (a : ℝ)*X j + (m : ℝ)*(b : ℝ)*Y j := by
    dsimp [X,Y]
    exact_mod_cast hX j
  have hYR (j : ℕ) : Y (j+R) = (b : ℝ)*X j + (a : ℝ)*Y j := by
    dsimp [X,Y]
    exact_mod_cast hY j
  have hUR (j : ℕ) : U j = (X j + 1) / (m : ℝ) := by
    apply (eq_div_iff hmR.ne').2
    rw [mul_comm]
    dsimp [U,X]
    exact_mod_cast hU j
  let E := Phases.exponential_of_pell_shift hmR.ne' hsq huR hUR hXR hYR
  let C : Fin d → ℝ := fun i => c n i
  let β : ℝ := B n
  have hs (M : ℕ) : ∃ k, M ≤ k ∧ Phases.affineAt U C β (n + R*k) := by
    let q := n % p
    have hq : q < p := Nat.mod_lt _ hp
    have hmod : n ≡ q [MOD R.gcd p] :=
      (Nat.mod_modEq n p).symm.of_dvd (Nat.gcd_dvd_right R p)
    obtain ⟨k,hk,hr⟩ := Phases.shift_hits_residue hp hR hq hmod (max M N)
    have hkN : N ≤ k := le_trans (le_max_right _ _) hk
    have hh : N ≤ n + R*k := by
      have hk' : k ≤ R*k := by simpa using Nat.mul_le_mul_right k hR
      omega
    have hc : c (n + R*k) = c n := by
      rw [← hcp.map_mod_nat (n + R*k), hr, show q = n%p from rfl, hcp.map_mod_nat]
    have hB : B (n + R*k) = B n := by
      rw [← hbp.map_mod_nat (n + R*k), hr, show q = n%p from rfl, hbp.map_mod_nat]
    have h' := h (n + R*k) hh
    rw [hc,hB] at h'
    refine ⟨k,le_trans (le_max_left _ _) hk,?_⟩
    unfold Phases.affineAt
    dsimp [U,C,β]
    exact_mod_cast h'
  obtain ⟨hA,hB,_⟩ := Phases.exponential_tail_rigidity (show 1 < e from he) (fun M => by
    obtain ⟨k,hk,h'⟩ := hs M
    exact ⟨k,hk,(E.affine_residual hn C β k).mp h'⟩)
  have hcoord (j : ℕ) :
      (s-1)*E.A j + (s+1)*E.B j = (s/(m : ℝ)) * (X j-Y j) := by
    change (s-1)*((X j+s*Y j)/(2*(m : ℝ))) + (s+1)*((X j-s*Y j)/(2*(m : ℝ))) =
      (s/(m : ℝ))*(X j-Y j)
    field_simp [hmR.ne']
    ring
  have hEqR : X n - Y n = ∑ i : Fin d, C i * (X (n-(i.val+1)) - Y (n-(i.val+1))) := by
    apply mul_left_cancel₀ (div_ne_zero hsr.ne' hmR.ne')
    calc
      (s/(m : ℝ))*(X n-Y n) = (s-1)*E.A n + (s+1)*E.B n := (hcoord n).symm
      _ = ∑ i : Fin d, C i * ((s/(m : ℝ))*(X (n-(i.val+1))-Y (n-(i.val+1)))) := by
        rw [sub_eq_zero.mp hA, sub_eq_zero.mp hB, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [← hcoord]
        ring
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
  have hEq : (P n).1 - (P n).2 =
      ∑ i : Fin d, c n i * ((P (n-(i.val+1))).1 - (P (n-(i.val+1))).2) := by
    dsimp [X,Y,C] at hEqR
    exact_mod_cast hEqR
  apply hbad
  rw [hEq]
  exact Finset.dvd_sum (fun i _ => dvd_mul_of_dvd_right (hprev i) (c n i))

/-- Instantiate the checked block vectors as a positive-index Pell sequence. -/
private theorem no_eventual_of_certificate {m : ℕ} {eps : Cert.Pair} {s : List Cert.Pair}
    (hm : 0 < m) (hR : 0 < s.length) (hu : Cert.norm m eps = 1)
    (he : (1 : ℝ) < (eps.1 : ℝ) + Real.sqrt (m : ℝ) * (eps.2 : ℝ))
    (hcong : (m : ℤ) ∣ eps.1 - 1)
    (hs : ∀ i : Fin s.length, (m : ℤ) ∣ (s.getD i.val (0,0)).1 + 1)
    {d n p : ℕ} (hp : 0 < p) (hn : d ≤ n)
    (hbad : ¬ (2 : ℤ) ∣ (Cert.vector m eps s n).1 - (Cert.vector m eps s n).2)
    (hprev : ∀ i : Fin d, (2 : ℤ) ∣
      (Cert.vector m eps s (Int.ofNat (n-(i.val+1)))).1 -
      (Cert.vector m eps s (Int.ofNat (n-(i.val+1)))).2) :
    ¬ EventuallyIntegerAffine (Cert.term m eps s) d p := by
  have hms : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hunit : eps.1^2 - (m : ℤ)*eps.2^2 = 1 := by
    simpa [Cert.norm,pow_two,mul_assoc] using hu
  refine no_eventual_of_odd_coordinate_difference (P := fun j => Cert.vector m eps s j)
    (R := s.length) (m := (m : ℤ)) (n := n) (a := eps.1) (b := eps.2)
    hms hR hp hunit ?_ ?_ ?_ ?_ hn hbad hprev
  · simpa using he
  · intro j
    exact congrArg Prod.fst (Cert.vector_shift m eps s hR j)
  · intro j
    simpa [Cert.mul,mul_comm,add_comm] using congrArg Prod.snd (Cert.vector_shift m eps s hR j)
  · intro j
    exact Cert.term_x_relation m eps s hR hcong hs j

theorem seq5_no_eventual_integer_lag_below_four {d p : ℕ} (hp : 0 < p) (hd : d < 4) :
    ¬ EventuallyIntegerAffine Cert.seq5 d p := by
  refine no_eventual_of_certificate (m := 5) (eps := Cert.eps5) (s := Cert.seed5)
    (n := 6) (by decide) (by decide) (by decide) ?_ (by decide) (by decide) hp
    (by omega) (by decide) ?_
  · have h := Real.sqrt_nonneg (5 : ℝ)
    norm_num [Cert.eps5]
    linarith
  · intro i
    have hh : ∀ j : Fin 3, (2 : ℤ) ∣
      (Cert.vector 5 Cert.eps5 Cert.seed5 (Int.ofNat (6-(j.val+1)))).1 -
      (Cert.vector 5 Cert.eps5 Cert.seed5 (Int.ofNat (6-(j.val+1)))).2 := by decide
    exact hh ⟨i.val,by have := i.isLt; omega⟩

theorem seq13_no_eventual_integer_lag_below_seven {d p : ℕ} (hp : 0 < p) (hd : d < 7) :
    ¬ EventuallyIntegerAffine Cert.seq13 d p := by
  refine no_eventual_of_certificate (m := 13) (eps := Cert.eps13) (s := Cert.seed13)
    (n := 8) (by decide) (by decide) (by decide) ?_ (by decide) (by decide) hp
    (by omega) (by decide) ?_
  · have h := Real.sqrt_nonneg (13 : ℝ)
    norm_num [Cert.eps13]
    linarith
  · intro i
    have hh : ∀ j : Fin 6, (2 : ℤ) ∣
      (Cert.vector 13 Cert.eps13 Cert.seed13 (Int.ofNat (8-(j.val+1)))).1 -
      (Cert.vector 13 Cert.eps13 Cert.seed13 (Int.ofNat (8-(j.val+1)))).2 := by decide
    exact hh ⟨i.val,by have := i.isLt; omega⟩

/-- For every increasing literal enumeration of positive solutions at m=5,
the exact integer affine lag with free period is four. -/
theorem literal_seq5_integer_minimum (u : ℕ → ℕ) (hu : StrictMono u)
    (hr : Set.range u = {n | 0 < n ∧ FloorSol 5 n}) :
    Assembly.IntPeriodicAffine (fun n => (u n : ℤ)) 4 4 ∧
    ∀ d p, 0 < p → EventuallyIntegerAffine (fun n => (u n : ℤ)) d p → 4 ≤ d := by
  obtain ⟨v,hv,hvr,hseq⟩ := SpecialSequences.literal_seq5
  rw [Windows.equal_of_strictMono_of_range_eq hu hv (hr.trans hvr.symm),hseq]
  refine ⟨SpecialRules.seq5_integer_periodic, ?_⟩
  intro d p hp h
  by_contra hh
  exact seq5_no_eventual_integer_lag_below_four hp (by omega) h

/-- For every increasing literal enumeration of positive solutions at m=13,
the exact integer affine lag with free period is seven. -/
theorem literal_seq13_integer_minimum (u : ℕ → ℕ) (hu : StrictMono u)
    (hr : Set.range u = {n | 0 < n ∧ FloorSol 13 n}) :
    Assembly.IntPeriodicAffine (fun n => (u n : ℤ)) 7 7 ∧
    ∀ d p, 0 < p → EventuallyIntegerAffine (fun n => (u n : ℤ)) d p → 7 ≤ d := by
  obtain ⟨v,hv,hvr,hseq⟩ := SpecialSequences.literal_seq13
  rw [Windows.equal_of_strictMono_of_range_eq hu hv (hr.trans hvr.symm),hseq]
  refine ⟨SpecialRules.seq13_integer_periodic, ?_⟩
  intro d p hp h
  by_contra hh
  exact seq13_no_eventual_integer_lag_below_seven hp (by omega) h

end A081097.IntegerMin
