import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Four flats with zero common intersection

The four-member step in the binary projective packing application of
Erdős 616.  A direct rank argument avoids introducing dual spaces:
summing over the three 4-cycles bounds the sum of pair ranks, and the
triple ranks supply the correction term in dimension seven.
-/

namespace Erdos616Projective.RankStructure

open Module

private theorem inf_dup {α : Type*} [SemilatticeInf α] (s t : α) :
    s ⊓ (s ⊓ t) = s ⊓ t := by
  rw [← inf_assoc, inf_idem]

private theorem four_sets {X : Type*} [Finite X] (A B C D : Set X) :
    (A ∪ B ∪ C ∪ D).ncard + (A ∩ B).ncard + (A ∩ C).ncard + (A ∩ D).ncard +
      (B ∩ C).ncard + (B ∩ D).ncard + (C ∩ D).ncard + (A ∩ B ∩ C ∩ D).ncard =
    A.ncard + B.ncard + C.ncard + D.ncard +
      (A ∩ B ∩ C).ncard + (A ∩ B ∩ D).ncard +
      (A ∩ C ∩ D).ncard + (B ∩ C ∩ D).ncard := by
  have h₁ := Set.ncard_union_add_ncard_inter A B
  have h₂ := Set.ncard_union_add_ncard_inter (A ∪ B) C
  have h₃ := Set.ncard_union_add_ncard_inter (A ∪ B ∪ C) D
  have h₄ := Set.ncard_union_add_ncard_inter (A ∩ C) (B ∩ C)
  have h₅ := Set.ncard_union_add_ncard_inter (A ∩ D) (B ∩ D)
  have h₆ := Set.ncard_union_add_ncard_inter (A ∩ D ∪ B ∩ D) (C ∩ D)
  have h₇ := Set.ncard_union_add_ncard_inter (A ∩ C ∩ D) (B ∩ C ∩ D)
  rw [Set.union_inter_distrib_right] at h₂
  rw [Set.union_inter_distrib_right, Set.union_inter_distrib_right] at h₃
  rw [Set.union_inter_distrib_right] at h₆
  simp only [Set.inter_comm, Set.inter_left_comm, Set.inter_self] at *
  omega

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]

local notation "Space" => Submodule (ZMod 2) V

/-- Dimension as a function of the submodule, with the ambient space fixed. -/
noncomputable def dim (A : Space) : ℕ := finrank (ZMod 2) A

local notation "rk" => dim

omit [FiniteDimensional (ZMod 2) V] in
private theorem dim_zero : dim (⊥ : Space) = 0 := finrank_bot _ _

private theorem pair_dimension (A B : Space) :
    rk A + rk B ≤ finrank (ZMod 2) V + rk (A ⊓ B : Space) := by
  unfold dim
  rw [← Submodule.finrank_sup_add_finrank_inf_eq A B]
  exact Nat.add_le_add_right (Submodule.finrank_le _) _

private theorem wedge (A B C : Space) :
    rk (A ⊓ B : Space) + rk (A ⊓ C : Space) ≤ rk A + rk (A ⊓ B ⊓ C : Space) := by
  unfold dim
  have h : (A ⊓ B) ⊔ (A ⊓ C) ≤ A := sup_le inf_le_left inf_le_left
  rw [← Submodule.finrank_sup_add_finrank_inf_eq (A ⊓ B) (A ⊓ C)]
  rw [show (A ⊓ B) ⊓ (A ⊓ C) = A ⊓ B ⊓ C by
    simp only [inf_comm, inf_left_comm, inf_dup]]
  exact Nat.add_le_add_right (Submodule.finrank_mono h) _

private theorem opposite (A B C D : Space) (h : A ⊓ B ⊓ C ⊓ D = ⊥) :
    rk (A ⊓ B ⊓ C : Space) + rk (A ⊓ B ⊓ D : Space) ≤ rk (A ⊓ B : Space) := by
  have w := wedge (A ⊓ B) C D
  rw [h, dim_zero, add_zero] at w
  exact w

/-- Sum the four wedge inequalities on a cycle and then bound its four
triple terms from above by each perfect matching in turn. -/
private theorem cycle_bound (A B C D : Space) (h : A ⊓ B ⊓ C ⊓ D = ⊥) :
    3 * (rk (A ⊓ B : Space) + rk (C ⊓ D : Space) +
      rk (A ⊓ C : Space) + rk (B ⊓ D : Space)) ≤
      2 * (rk A + rk B + rk C + rk D) ∧
    2 * (rk (A ⊓ B : Space) + rk (C ⊓ D : Space) +
      rk (A ⊓ C : Space) + rk (B ⊓ D : Space)) ≤
      rk A + rk B + rk C + rk D + rk (A ⊓ B ⊓ C : Space) +
      rk (A ⊓ B ⊓ D : Space) + rk (A ⊓ C ⊓ D : Space) + rk (B ⊓ C ⊓ D : Space) := by
  have w₁ := wedge A B C
  have w₂ := wedge B A D
  have w₃ := wedge C A D
  have w₄ := wedge D B C
  have s₁ := opposite A B C D h
  have s₂ := opposite C D A B (by rw [← h]; ac_rfl)
  have s₃ := opposite A C B D (by rw [← h]; ac_rfl)
  have s₄ := opposite B D A C (by rw [← h]; ac_rfl)
  simp only [inf_comm, inf_left_comm] at *
  constructor <;> omega

private theorem card_space (A : Space) :
    (A : Set V).ncard = 2 ^ rk A := by
  unfold dim
  change Nat.card A = 2 ^ finrank (ZMod 2) A
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_eq_fintype_card, ZMod.card]

private theorem four_spaces [Finite V] (A B C D : Space) (h : A ⊓ B ⊓ C ⊓ D = ⊥) :
    (((A : Set V) ∪ B ∪ C ∪ D) \ {0}).ncard + 2 +
      2 ^ rk (A ⊓ B : Space) + 2 ^ rk (A ⊓ C : Space) + 2 ^ rk (A ⊓ D : Space) +
      2 ^ rk (B ⊓ C : Space) + 2 ^ rk (B ⊓ D : Space) + 2 ^ rk (C ⊓ D : Space) =
    2 ^ rk A + 2 ^ rk B + 2 ^ rk C + 2 ^ rk D + 2 ^ rk (A ⊓ B ⊓ C : Space) +
      2 ^ rk (A ⊓ B ⊓ D : Space) + 2 ^ rk (A ⊓ C ⊓ D : Space) +
      2 ^ rk (B ⊓ C ⊓ D : Space) := by
  have h₀ : (0 : V) ∈ (A : Set V) ∪ B ∪ C ∪ D := by simp
  have h₁ := Set.ncard_sdiff_singleton_add_one h₀
  have h₂ := four_sets (A : Set V) B C D
  simp only [← Submodule.coe_inf, h, card_space, dim_zero, pow_zero] at h₂
  omega

private theorem exp7 (a : ℕ) (h : 4 ≤ a) (h' : a ≤ 5) : 2 ^ a + 48 = 16 * a := by
  have : a = 4 ∨ a = 5 := by omega
  rcases this with rfl | rfl <;> decide

private theorem exp9 (a : ℕ) (h : 5 ≤ a) (h' : a ≤ 7) : 2 ^ a + 208 ≤ 48 * a := by
  have : a = 5 ∨ a = 6 ∨ a = 7 := by omega
  rcases this with rfl | rfl | rfl <;> decide

private theorem exp_lower (a : ℕ) : 2 * a ≤ 2 ^ a := by
  induction a with
  | zero => decide
  | succ n ih =>
    rcases n with _ | n
    · decide
    · rw [pow_succ]
      omega

set_option maxHeartbeats 1500000 in
/-- Four binary 7-spaces in dimension 10, pair ranks at most 5, and
trivial common intersection have at least 382 nonzero points in their union. -/
theorem seven [Finite V] (hn : finrank (ZMod 2) V = 10)
    (A B C D : Space) (hA : rk A = 7) (hB : rk B = 7)
    (hC : rk C = 7) (hD : rk D = 7) (h : A ⊓ B ⊓ C ⊓ D = ⊥)
    (hab : rk (A ⊓ B : Space) ≤ 5) (hac : rk (A ⊓ C : Space) ≤ 5)
    (had : rk (A ⊓ D : Space) ≤ 5) (hbc : rk (B ⊓ C : Space) ≤ 5)
    (hbd : rk (B ⊓ D : Space) ≤ 5) (hcd : rk (C ⊓ D : Space) ≤ 5) :
    382 ≤ (((A : Set V) ∪ B ∪ C ∪ D) \ {0}).ncard := by
  have d₁ := exp7 _ (by have := pair_dimension A B; omega) hab
  have d₂ := exp7 _ (by have := pair_dimension A C; omega) hac
  have d₃ := exp7 _ (by have := pair_dimension A D; omega) had
  have d₄ := exp7 _ (by have := pair_dimension B C; omega) hbc
  have d₅ := exp7 _ (by have := pair_dimension B D; omega) hbd
  have d₆ := exp7 _ (by have := pair_dimension C D; omega) hcd
  have t₁ := exp_lower (rk (A ⊓ B ⊓ C : Space))
  have t₂ := exp_lower (rk (A ⊓ B ⊓ D : Space))
  have t₃ := exp_lower (rk (A ⊓ C ⊓ D : Space))
  have t₄ := exp_lower (rk (B ⊓ C ⊓ D : Space))
  have g₁ := cycle_bound A B C D h
  have g₂ := cycle_bound A B D C (by rw [← h]; ac_rfl)
  have g₃ := cycle_bound A C D B (by rw [← h]; ac_rfl)
  have s := four_spaces A B C D h
  simp only [hA, hB, hC, hD, inf_comm, inf_left_comm] at *
  omega

set_option maxHeartbeats 1500000 in
/-- Four binary 9-spaces in dimension 13, pair ranks at most 7, and
trivial common intersection have at least 1566 nonzero points in their union. -/
theorem nine [Finite V] (hn : finrank (ZMod 2) V = 13)
    (A B C D : Space) (hA : rk A = 9) (hB : rk B = 9)
    (hC : rk C = 9) (hD : rk D = 9) (h : A ⊓ B ⊓ C ⊓ D = ⊥)
    (hab : rk (A ⊓ B : Space) ≤ 7) (hac : rk (A ⊓ C : Space) ≤ 7)
    (had : rk (A ⊓ D : Space) ≤ 7) (hbc : rk (B ⊓ C : Space) ≤ 7)
    (hbd : rk (B ⊓ D : Space) ≤ 7) (hcd : rk (C ⊓ D : Space) ≤ 7) :
    1566 ≤ (((A : Set V) ∪ B ∪ C ∪ D) \ {0}).ncard := by
  have d₁ := exp9 _ (by have := pair_dimension A B; omega) hab
  have d₂ := exp9 _ (by have := pair_dimension A C; omega) hac
  have d₃ := exp9 _ (by have := pair_dimension A D; omega) had
  have d₄ := exp9 _ (by have := pair_dimension B C; omega) hbc
  have d₅ := exp9 _ (by have := pair_dimension B D; omega) hbd
  have d₆ := exp9 _ (by have := pair_dimension C D; omega) hcd
  have g₁ := (cycle_bound A B C D h).1
  have g₂ := (cycle_bound A B D C (by rw [← h]; ac_rfl)).1
  have g₃ := (cycle_bound A C D B (by rw [← h]; ac_rfl)).1
  have pp := Nat.zero_le (2 ^ rk (A ⊓ B ⊓ C : Space) + 2 ^ rk (A ⊓ B ⊓ D : Space) +
    2 ^ rk (A ⊓ C ⊓ D : Space) + 2 ^ rk (B ⊓ C ⊓ D : Space))
  have s := four_spaces A B C D h
  simp only [hA, hB, hC, hD, inf_comm, inf_left_comm] at *
  omega

end Erdos616Projective.RankStructure
