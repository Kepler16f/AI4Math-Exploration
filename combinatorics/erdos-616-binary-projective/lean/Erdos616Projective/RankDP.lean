import Std

/-!
# Exact avoidance certificate for the binary projective version of Erdős 616

This module uses only Std. All computations are checked by the kernel. The
integer table Q(r,s) encodes the rational lower bound P(r,s)=168 Q(r,s)/8^r.
For every valid (r,s) the claimed minimum is checked both ways. The main
induction applies to *any* family of counts obeying the stated hyperplane
and extension hypotheses. It does not itself construct linear maps.

The last section replaces the two uses of the real exponential in the
probabilistic argument by explicit, slightly stronger finite rational bounds.
-/

namespace Erdos616Projective.RankDP

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
set_option exponentiation.threshold 50000

/-- The order of GL(3,2), counting ordered bases. -/
theorem gl_order : (8-1)*(8-2)*(8-4) = 168 := by decide +kernel

/-- Zero outside the triangular range 4 ≤ r ≤ s ≤ 14. -/
def Q (r s : Nat) : Nat :=
  match r with
  | 4 => [0, 0, 0, 0, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1][s]?.getD 0
  | 5 => [0, 0, 0, 0, 0, 77, 66, 55, 50, 40, 36, 27, 24, 16, 14][s]?.getD 0
  | 6 => [0, 0, 0, 0, 0, 0, 539, 462, 385, 308, 264, 198, 165, 110, 100][s]?.getD 0
  | 7 => [0, 0, 0, 0, 0, 0, 0, 3773, 3234, 2695, 2156, 1617, 1386, 924, 770][s]?.getD 0
  | 8 => [0, 0, 0, 0, 0, 0, 0, 0, 26411, 22638, 18865, 15092, 11319, 7546, 6468][s]?.getD 0
  | 9 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 184877, 158466, 132055, 105644, 79233, 52822][s]?.getD 0
  | 10 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1294139, 1109262, 924385, 739508, 554631][s]?.getD 0
  | _ => 0

/-- j points lie outside the chosen hyperplane; s-j span it. -/
def Allowed (r s j : Nat) : Prop :=
  1 ≤ j ∧ j ≤ s - r + 1 ∧ 2*j < s

instance (r s j : Nat) : Decidable (Allowed r s j) := by
  unfold Allowed
  infer_instance

theorem base (s : Nat) (hs : 4 ≤ s) (ht : s ≤ 14) :
    Q 4 s = 15 - s := by
  have c : ∀ t : Fin 15, 4 ≤ t.val → Q 4 t.val = 15 - t.val := by decide +kernel
  exact c ⟨s, by omega⟩ hs

private theorem cert :
    ∀ r : Fin 11, ∀ s : Fin 15, 5 ≤ r.val → r.val ≤ s.val →
      (∀ j : Fin 7, Allowed r.val s.val j.val →
        Q r.val s.val ≤ Q (r.val-1) (s.val-j.val) * (8-j.val)) ∧
      (∃ j : Fin 7, Allowed r.val s.val j.val ∧
        Q r.val s.val = Q (r.val-1) (s.val-j.val) * (8-j.val)) := by
  decide +kernel

/-- Certifies the actual minimum, not just one selected transition. -/
theorem recurrence (r s : Nat) (hr : 5 ≤ r) (hu : r ≤ 10)
    (hs : r ≤ s) (ht : s ≤ 14) :
    (∀ j : Nat, Allowed r s j → Q r s ≤ Q (r-1) (s-j) * (8-j)) ∧
    (∃ j : Nat, Allowed r s j ∧ Q r s = Q (r-1) (s-j) * (8-j)) := by
  obtain ⟨lo, ⟨j, hj, he⟩⟩ :=
    cert ⟨r, by omega⟩ ⟨s, by omega⟩ hr hs
  refine ⟨?_, j.val, hj, he⟩
  intro i hi
  have hi7 : i < 7 := by unfold Allowed at hi; omega
  exact lo ⟨i, hi7⟩ hi

/-- Counts r,s,n can represent a witness set of rank r and cardinality s
with n successful surjective maps. The geometric hypotheses are explicit:
a lower bound in rank four; in higher rank the existence of one legal
hyperplane and the lower bound from extending each of its successful maps. -/
structure CountingLaws (Counts : Nat → Nat → Nat → Prop) : Prop where
  atFour : ∀ s n, 4 ≤ s → s ≤ 14 → Counts 4 s n → 168 * (15-s) ≤ n
  extendMap : ∀ r s n, 5 ≤ r → r ≤ 10 → r ≤ s → s ≤ 14 → Counts r s n →
    ∃ j m, Allowed r s j ∧ Counts (r-1) (s-j) m ∧ m * (8-j) ≤ n

theorem count_bound {Counts : Nat → Nat → Nat → Prop} (laws : CountingLaws Counts)
    (r s n : Nat) (hr : 4 ≤ r) (hu : r ≤ 10) (hs : r ≤ s) (ht : s ≤ 14)
    (hc : Counts r s n) : 168 * Q r s ≤ n := by
  induction r generalizing s n with
  | zero => omega
  | succ r ih =>
    by_cases h : r+1 = 4
    · rw [h] at hc ⊢
      rw [base s (by omega) ht]
      exact laws.atFour s n (by omega) ht hc
    have h5 : 5 ≤ r+1 := by omega
    obtain ⟨j, m, hj, hm, hx⟩ := laws.extendMap (r+1) s n h5 hu hs ht hc
    have hsmall := (recurrence (r+1) s h5 hu hs ht).1 j hj
    have hspan : r ≤ s-j := by unfold Allowed at hj; omega
    have hprev := ih (s-j) m (by omega) (by omega) hspan (by omega) hm
    calc
      168 * Q (r+1) s ≤ 168 * (Q r (s-j) * (8-j)) := Nat.mul_le_mul_left 168 hsmall
      _ = 168 * Q r (s-j) * (8-j) := (Nat.mul_assoc _ _ _).symm
      _ ≤ m * (8-j) := Nat.mul_le_mul_right _ hprev
      _ ≤ n := hx

/-- Geometric inputs: N successful maps on the span, each contributes
8^(10-r) distinct surjections on the full space, at most 168 per kernel. -/
theorem kernel_bound {Counts : Nat → Nat → Nat → Prop} (laws : CountingLaws Counts)
    (r N A : Nat) (hr : 4 ≤ r) (hu : r ≤ 10) (hc : Counts r 14 N)
    (hker : N * 8^(10-r) ≤ 168 * A) : Q r 14 * 8^(10-r) ≤ A := by
  have h := count_bound laws r 14 N hr hu (by omega) (by omega) hc
  apply Nat.le_of_mul_le_mul_left (c := 168) _ (by decide)
  rw [← Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_right _ h) hker

theorem rank_counts :
    (List.range 7).map (fun i => Q (4+i) 14 * 8^(10-(4+i))) =
      [262144, 458752, 409600, 394240, 413952, 422576, 554631] := by
  decide +kernel

theorem min_avoid (r : Nat) (hr : 4 ≤ r) (hu : r ≤ 10) :
    (if r = 4 then 262144 else 394240) ≤ Q r 14 * 8^(10-r) := by
  have h : ∀ i : Fin 11, 4 ≤ i.val →
      (if i.val = 4 then 262144 else 394240) ≤ Q i.val 14 * 8^(10-i.val) := by
    decide +kernel
  exact h ⟨r, by omega⟩ hr

/-! ## Direct rational estimates for the hard-core sampling argument -/

/-- Closed neighbourhood size. -/
def D (m k : Nat) : Nat := 1 + 2 * (2^m - 1) * (2^k - 1)

theorem sizes : D 7 3 = 1779 ∧ D 9 4 = 15331 := by decide +kernel

/-- Thus D⁻¹(1−1/D)^(D−1) ≥ 4/(11D); no limit or approximation. -/
theorem inclusion7 : 4 * (D 7 3)^(D 7 3 - 1) ≤ 11 * (D 7 3 - 1)^(D 7 3 - 1) := by
  decide +kernel

theorem inclusion9 : 4 * (D 9 4)^(D 9 4 - 1) ≤ 11 * (D 9 4 - 1)^(D 9 4 - 1) := by
  decide +kernel

/-- Quantitative block estimate in exact rational form. -/
theorem block7 : 8 * (11*D 7 3-4)^4893 ≤ 3 * (11*D 7 3)^4893 := by
  decide +kernel

theorem block9 : 8 * (11*D 9 4-4)^42161 ≤ 3 * (11*D 9 4)^42161 := by
  decide +kernel

/-- If each block of d trials has failure-factor ≤ 3/8, a product of A
single-trial factors is at most (3/8)^t whenever d*t ≤ A.
Written after clearing denominators. -/
theorem blocks {a b d A t : Nat} (hab : a ≤ b)
    (hb : 8*a^d ≤ 3*b^d) (ht : d*t ≤ A) :
    8^t * a^A ≤ 3^t * b^A := by
  have h := Nat.pow_le_pow_left hb t
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h
  have h' := Nat.mul_le_mul h (Nat.pow_le_pow_left hab (A - d*t))
  rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add,
      Nat.add_sub_of_le ht] at h'
  exact h'

/-- N events, each of probability ≤ (a/b)^A, have sum of probabilities
strictly below 1/4. -/
theorem quarter {a b d A t N : Nat} (hab : a ≤ b) (hpos : 0 < b)
    (hb : 8*a^d ≤ 3*b^d) (ht : d*t ≤ A) (hN : 4*N*3^t < 8^t) :
    4*N*a^A < b^A := by
  have h := Nat.mul_le_mul_left (4*N) (blocks hab hb ht)
  apply Nat.lt_of_mul_lt_mul_left (a := 8^t)
  rw [Nat.mul_left_comm (8^t) (4*N)]
  exact Nat.lt_of_le_of_lt h (by
    rw [← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hN (Nat.pow_pos hpos))

/-- A small factorial definition avoids a dependency on Mathlib. -/
def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fact n

theorem rankFourBudget (N : Nat) (hN : N ≤ 15 * 2^40) :
    4*N*3^53 < 8^53 := by
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hN))
    (by decide +kernel)

theorem rankHighBudget (N : Nat) (hN : N * fact 14 ≤ 1024^14) :
    4*N*3^80 < 8^80 := by
  have hc := Nat.mul_le_mul_right (3^80) (Nat.mul_le_mul_left 4 hN)
  apply Nat.lt_of_mul_lt_mul_right (a := fact 14)
  rw [Nat.mul_assoc, Nat.mul_comm (3^80), ← Nat.mul_assoc, Nat.mul_assoc 4 N]
  exact Nat.lt_of_le_of_lt hc (by decide +kernel)

theorem nineBudget (N : Nat) (hN : N ≤ 2^390) :
    4*N*3^393 < 8^393 := by
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hN))
    (by decide +kernel)

theorem rankFourQuarter (A N : Nat) (hA : 262144 ≤ A) (hN : N ≤ 15 * 2^40) :
    4*N*(11*D 7 3-4)^A < (11*D 7 3)^A :=
  quarter (Nat.sub_le _ _) (by decide) block7 (t := 53) (by omega) (rankFourBudget N hN)

theorem rankHighQuarter (A N : Nat) (hA : 394240 ≤ A) (hN : N * fact 14 ≤ 1024^14) :
    4*N*(11*D 7 3-4)^A < (11*D 7 3)^A :=
  quarter (Nat.sub_le _ _) (by decide) block7 (t := 80) (by omega) (rankHighBudget N hN)

theorem nineQuarter (A N : Nat) (hA : 2^36 ≤ 124*A) (hN : N ≤ 2^390) :
    4*N*(11*D 9 4-4)^A < (11*D 9 4)^A :=
  quarter (Nat.sub_le _ _) (by decide) block9 (t := 393) (by omega) (nineBudget N hN)

/-- If an unnormalised weighted bad mass B satisfies the union estimate
B/W ≤ N (a/b)^A then 4B < W. -/
theorem massQuarter {a b A W B N : Nat} (hW : 0 < W)
    (hunion : B*b^A ≤ W*(N*a^A)) (hnum : 4*N*a^A < b^A) :
    4*B < W := by
  apply Nat.lt_of_mul_lt_mul_right (a := b^A)
  rw [Nat.mul_assoc]
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4 hunion) ?_
  rw [Nat.mul_left_comm 4 W, ← Nat.mul_assoc 4 N]
  exact Nat.mul_lt_mul_of_pos_left hnum hW

/-- Arithmetic union bound for the two rank classes, without any
independence assumption. The two displayed union inequalities are inputs. -/
theorem sevenUnion (W B₄ B₅ N₄ N₅ A₄ A₅ : Nat) (hW : 0 < W)
    (h4 : N₄ ≤ 15*2^40) (h5 : N₅ * fact 14 ≤ 1024^14)
    (ha4 : 262144 ≤ A₄) (ha5 : 394240 ≤ A₅)
    (u4 : B₄ * (11*D 7 3)^A₄ ≤ W * (N₄ * (11*D 7 3-4)^A₄))
    (u5 : B₅ * (11*D 7 3)^A₅ ≤ W * (N₅ * (11*D 7 3-4)^A₅)) :
    B₄ + B₅ < W := by
  have a := massQuarter hW u4 (rankFourQuarter _ _ ha4 h4)
  have b := massQuarter hW u5 (rankHighQuarter _ _ ha5 h5)
  omega

/-- Nine-dimensional counterpart. -/
theorem nineUnion (W B N A : Nat) (hW : 0 < W) (hN : N ≤ 2^390)
    (hA : 2^36 ≤ 124*A)
    (u : B * (11*D 9 4)^A ≤ W * (N * (11*D 9 4-4)^A)) : B < W := by
  have h := massQuarter hW u (nineQuarter A N hA hN)
  omega

end Erdos616Projective.RankDP
