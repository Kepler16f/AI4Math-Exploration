import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union

namespace Rank36
open Finset
variable {α : Type*} [DecidableEq α]

def Uniform (F : Set (Finset α)) : Prop := ∀ A ∈ F, A.card = 36

def Local (F : Set (Finset α)) : Prop :=
  ∀ S : Finset (Finset α), (∀ E ∈ S, E ∈ F) → S.Nonempty →
    S.card ≤ 7 → (S.biUnion id).card ≤ 105 → ∃ x, ∀ E ∈ S, x ∈ E

def Avoids (F : Set (Finset α)) : Prop :=
  ∀ T : Finset α, T.card ≤ 7 → ∃ E ∈ F, Disjoint E T

def Hits (T : Finset α) (F : Set (Finset α)) : Prop :=
  ∀ E ∈ F, (T ∩ E).Nonempty

theorem avoids_or_cover (F : Set (Finset α)) :
    Avoids F ∨ ∃ T : Finset α, T.card ≤ 7 ∧ Hits T F := by
  classical
  by_cases h : Avoids F
  · exact Or.inl h
  · right
    unfold Avoids at h
    push Not at h
    obtain ⟨T, hc, ha⟩ := h
    exact ⟨T,hc, fun E eF ↦ Finset.not_disjoint_iff_nonempty_inter.mp
      (by intro d; exact ha E eF d.symm)⟩

private theorem card₂ (A B : Finset α) : ({A,B} : Finset (Finset α)).card ≤ 2 := by
  have := card_insert_le A ({B} : Finset (Finset α))
  simpa using this

private theorem card₃ (A B C : Finset α) : ({A,B,C} : Finset (Finset α)).card ≤ 3 := by
  have := card_insert_le A ({B,C} : Finset (Finset α))
  have := card₂ B C
  omega

private theorem card₄ (A B C D : Finset α) :
    ({A,B,C,D} : Finset (Finset α)).card ≤ 4 := by
  have := card_insert_le A ({B,C,D} : Finset (Finset α))
  have := card₃ B C D
  omega

private theorem common₂ {F : Set (Finset α)} (hU : Uniform F) (hL : Local F)
    {A B : Finset α} (aF : A ∈ F) (bF : B ∈ F) : (A ∩ B).Nonempty := by
  have hu := card_union_add_card_inter A B
  have ha := hU A aF
  have hb := hU B bF
  have h := hL {A,B} (by simpa using And.intro aF bF)
    (by simp) (by have := card₂ A B; omega) (by
      rw [biUnion_insert]; simp only [id_eq]
      have h' : ({B} : Finset (Finset α)).biUnion id = B := by simp
      rw [h']; omega)
  obtain ⟨x,hx⟩ := h
  exact ⟨x, mem_inter.mpr ⟨hx A (by simp), hx B (by simp)⟩⟩

private theorem card_union₃ (A B C : Finset α) :
    (A ∪ (B ∪ C)).card + (A ∩ B).card + (A ∩ C).card + (B ∩ C).card =
    A.card + B.card + C.card + (A ∩ (B ∩ C)).card := by
  have h := card_union_add_card_inter A (B ∪ C)
  have h' := card_union_add_card_inter B C
  have hh := card_union_add_card_inter (A ∩ B) (A ∩ C)
  have he : (A ∩ B) ∩ (A ∩ C) = A ∩ (B ∩ C) := by
    ext x
    simp only [mem_inter]
    tauto
  rw [← inter_union_distrib_left, he] at hh
  -- The intersection of the two overlaps is the triple trace.
  omega

theorem common₃ {F : Set (Finset α)} (hU : Uniform F) (hL : Local F)
    {A B C : Finset α} (aF : A ∈ F) (bF : B ∈ F) (cF : C ∈ F) :
    (A ∩ (B ∩ C)).Nonempty := by
  by_contra! hn
  have hz : (A ∩ (B ∩ C)).card = 0 := card_eq_zero.mpr hn
  have hab := card_pos.mpr (common₂ hU hL aF bF)
  have hac := card_pos.mpr (common₂ hU hL aF cF)
  have hbc := card_pos.mpr (common₂ hU hL bF cF)
  have u := card_union₃ A B C
  have ha := hU A aF
  have hb := hU B bF
  have hc := hU C cF
  obtain ⟨x,hx⟩ := hL {A,B,C} (by simpa using And.intro aF (And.intro bF cF))
    (by simp) (by have := card₃ A B C; omega) (by
      rw [biUnion_insert, biUnion_insert]; simp only [id_eq]
      have h' : ({C} : Finset (Finset α)).biUnion id = C := by simp
      rw [h']; omega)
  exact (not_nonempty_iff_eq_empty.mpr hn) ⟨x, mem_inter.mpr ⟨hx A (by simp), mem_inter.mpr ⟨hx B (by simp),hx C (by simp)⟩⟩⟩

theorem pair_ge {F : Set (Finset α)} (hU : Uniform F) (hL : Local F) (hA : Avoids F)
    {A B : Finset α} (aF : A ∈ F) (bF : B ∈ F) : 8 ≤ (A ∩ B).card := by
  by_contra! hh
  obtain ⟨C,cF,hc⟩ := hA (A ∩ B) (by omega)
  obtain ⟨x,hx⟩ := common₃ hU hL aF bF cF
  simp only [mem_inter] at hx
  exact Finset.disjoint_left.mp hc hx.2.2 (mem_inter.mpr ⟨hx.1,hx.2.1⟩)

theorem small_triple {F : Set (Finset α)} (hU : Uniform F) (hL : Local F) (hA : Avoids F)
    {A B C : Finset α} (aF : A ∈ F) (bF : B ∈ F) (cF : C ∈ F)
    (hT : (A ∩ (B ∩ C)).card ≤ 7) :
    (A ∩ B).card + (A ∩ C).card ≤ 15 + (A ∩ (B ∩ C)).card := by
  let T := A ∩ (B ∩ C)
  let P := B ∩ C
  have hTP : T ⊆ P := inter_subset_right
  have hpd := card_sdiff_add_card_eq_card hTP
  have hp : 8 ≤ P.card := pair_ge hU hL hA bF cF
  change T.card ≤ 7 at hT
  obtain ⟨S,hS,hSc⟩ := exists_subset_card_eq (s := P \ T) (n := 7 - T.card) (by omega)
  have hTS : Disjoint T S := by
    apply Finset.disjoint_left.mpr
    intro x xt xs
    exact (mem_sdiff.mp (hS xs)).2 xt
  let K := T ∪ S
  have hk : K.card = 7 := by
    have h0 := card_union_of_disjoint hTS
    change T.card ≤ 7 at hT
    change (T ∪ S).card = 7
    omega
  obtain ⟨D,dF,hd⟩ := hA K hk.le
  have hdu : (D ∩ (B ∩ C)).card + 7 ≤ (B ∩ C).card := by
    have dj : Disjoint (D ∩ P) K := disjoint_left.mpr fun x hx ↦ disjoint_left.mp hd (mem_inter.mp hx).1
    have sub : (D ∩ P) ∪ K ⊆ P := by
      exact union_subset inter_subset_right (union_subset hTP fun _ hx ↦ (mem_sdiff.mp (hS hx)).1)
    have c0 := card_le_card sub
    have c1 := card_union_of_disjoint dj
    change (D ∩ P).card + 7 ≤ P.card
    omega
  have dl : 106 ≤ (D ∪ (A ∪ (B ∪ C))).card := by
    by_contra! hc
    obtain ⟨x,hx⟩ := hL {D,A,B,C}
      (by simpa using And.intro dF (And.intro aF (And.intro bF cF)))
      (by simp) (by have := card₄ D A B C; omega) (by
        rw [biUnion_insert, biUnion_insert, biUnion_insert]; simp only [id_eq]
        have h' : ({C} : Finset (Finset α)).biUnion id = C := by simp
        rw [h']; omega)
    apply disjoint_left.mp hd (hx D (by simp))
    exact mem_union_left _ (mem_inter.mpr ⟨hx A (by simp),mem_inter.mpr ⟨hx B (by simp),hx C (by simp)⟩⟩)
  have hDabc := card_union_add_card_inter D (A ∪ (B ∪ C))
  have hAbc := card_union₃ A B C
  have hDbc := card_union_add_card_inter (D ∩ B) (D ∩ C)
  have he : (D ∩ B) ∩ (D ∩ C) = D ∩ (B ∩ C) := by
    ext x
    simp only [mem_inter]
    tauto
  rw [← inter_union_distrib_left, he] at hDbc
  have mono : (D ∩ (B ∪ C)).card ≤ (D ∩ (A ∪ (B ∪ C))).card :=
    card_le_card (inter_subset_inter Subset.rfl (subset_union_right))
  have db := pair_ge hU hL hA dF bF
  have dc := pair_ge hU hL hA dF cF
  have ha := hU A aF
  have hb := hU B bF
  have hc := hU C cF
  have hdc := hU D dF
  change (A ∩ B).card + (A ∩ C).card ≤ 15 + T.card
  change (A ∪ (B ∪ C)).card + (A ∩ B).card + (A ∩ C).card +
    (B ∩ C).card = A.card + B.card + C.card + T.card at hAbc
  omega
end Rank36
