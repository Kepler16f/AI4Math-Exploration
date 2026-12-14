import Rank36Base

namespace Rank36
open Finset
variable {α : Type*} [DecidableEq α] {F : Set (Finset α)}

private theorem small_union_cover (u : Uniform F) (l : Local F) (av : Avoids F)
    {A B D W : Finset α} (aF : A ∈ F) (bF : B ∈ F) (dF : D ∈ F)
    (small : ((A ∩ B) ∩ D).card ≤ 7) (cov : W ⊆ A ∪ B) (sz : (D ∩ W).card = 15) :
    D ∩ (A ∪ B) = D ∩ W := by
  have h := small_triple u l av dF aF bF (by rw [inter_comm D]; exact small)
  have e := card_union_add_card_inter (D ∩ A) (D ∩ B)
  have he : (D ∩ A) ∩ (D ∩ B) = (A ∩ B) ∩ D := by ext x; simp; tauto
  rw [← inter_union_distrib_left,he] at e
  rw [inter_comm D (A ∩ B)] at h
  apply (eq_of_subset_of_card_le (inter_subset_inter (Subset.rfl) cov) (by omega)).symm

/-- Distinct 15-point traces on the common triangle core do not
share any point outside the core. -/
theorem no_common_out (u : Uniform F) (l : Local F) (av : Avoids F)
    {W A B C : Finset α} (aF : A ∈ F) (bF : B ∈ F) (cF : C ∈ F)
    (_ab : (A ∩ B).card = 8) (ac : (A ∩ C).card = 8) (bc : (B ∩ C).card = 8)
    (core : W = (A ∩ B) ∪ (A ∩ C) ∪ (B ∩ C)) (cw : (C ∩ W).card = 15)
    (D : Finset α) (dF : D ∈ F) (sz : (D ∩ W).card = 15) (diff : D ∩ W ≠ C ∩ W) :
    C ∩ D ⊆ W := by
  have covA : W ⊆ A ∪ C := by
    rw [core]
    exact union_subset
      (union_subset (inter_subset_left.trans subset_union_left) (inter_subset_right.trans subset_union_right))
      (inter_subset_right.trans subset_union_right)
  have covB : W ⊆ B ∪ C := by
    rw [core]
    exact union_subset
      (union_subset (inter_subset_right.trans subset_union_left) (inter_subset_right.trans subset_union_right))
      (inter_subset_right.trans subset_union_right)
  have cw2 : C ∩ W ⊆ (A ∩ C) ∪ (B ∩ C) := by
    intro x hx
    obtain ⟨xc,xw⟩ := mem_inter.mp hx
    rw [core] at xw
    rcases mem_union.mp xw with xy | xy
    · rcases mem_union.mp xy with ab | aC
      · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp ab).1,xc⟩)
      · exact mem_union_left _ aC
    · exact mem_union_right _ xy
  have notBoth : ¬ (A ∩ C ⊆ D ∧ B ∩ C ⊆ D) := by
    rintro ⟨qa,qb⟩
    have sub : C ∩ W ⊆ D ∩ W := fun x hx ↦
      mem_inter.mpr ⟨union_subset qa qb (cw2 hx),(mem_inter.mp hx).2⟩
    exact diff (eq_of_subset_of_card_le sub (by omega)).symm
  have finish {M : Finset α} (eq : D ∩ (M ∪ C) = D ∩ W) : C ∩ D ⊆ W := by
    intro x hx
    obtain ⟨xc,xd⟩ := mem_inter.mp hx
    have h : x ∈ D ∩ (M ∪ C) := mem_inter.mpr ⟨xd, mem_union_right _ xc⟩
    rw [eq] at h
    exact (mem_inter.mp h).2
  by_cases qa : A ∩ C ⊆ D
  · have qb : ¬ B ∩ C ⊆ D := fun h ↦ notBoth ⟨qa,h⟩
    have hd : ((B ∩ C) ∩ D).card < (B ∩ C).card :=
      card_lt_card ⟨inter_subset_left,fun h ↦ qb (h.trans inter_subset_right)⟩
    exact finish (small_union_cover u l av bF cF dF (by omega) covB sz)
  · have hd : ((A ∩ C) ∩ D).card < (A ∩ C).card :=
      card_lt_card ⟨inter_subset_left,fun h ↦ qa (h.trans inter_subset_right)⟩
    exact finish (small_union_cover u l av aF cF dF (by omega) covA sz)

end Rank36

#print axioms Rank36.no_common_out
