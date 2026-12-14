import Rank36Lower

/-!
# Small explicit witnesses for the padded examples at rank 36

The 43-point family is Stone’s general six-wise example for r = 5x+1,
x = 7 (rank-26 geometry, §1). The other two use the Erdős–Hajnal–Tuza
padding. These are statements about the displayed examples only. In
particular, they do not settle the universal upper bound at budget 104.
-/
namespace Rank36Witnesses
open Finset Rank36Lower

private theorem realize {n k p u : ℕ} (d : ℕ) (I : Finset (Finset (Fin n)))
    (hI : ∀ e ∈ I, e.card = k) (hp : I.card = p) (hp2 : 2 ≤ p)
    (hu : (I.biUnion id).card = u)
    (hno : ¬ ∃ x : Fin n, ∀ e ∈ I, x ∈ e) :
    ∃ S ⊆ family n k d, S.card = p ∧ (S.biUnion id).card = u + p*d ∧
      ¬ ∃ x, ∀ e ∈ S, x ∈ e := by
  let S := I.image (edge d)
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_image.mpr ⟨a, Finset.mem_powersetCard.mpr ⟨subset_univ _, hI a ha⟩, rfl⟩
  · exact (Finset.card_image_of_injective I edge_injective).trans hp
  · dsimp only [S]
    rw [union_eq, Finset.card_disjSum, hu, Finset.card_product, hp,
        Finset.card_univ, Fintype.card_fin]
  · rintro ⟨x, hx⟩
    have hx' : ∀ a ∈ I, x ∈ edge d a :=
      fun a ha => hx _ (Finset.mem_image_of_mem (edge d) ha)
    cases x with
    | inl a =>
      exact hno ⟨a, fun e he => Finset.inl_mem_disjSum.mp (hx' e he)⟩
    | inr b =>
      have h : ∀ a ∈ I, b.1 = a := by
        intro a ha
        exact Finset.mem_singleton.mp (Finset.mem_product.mp
          (Finset.inr_mem_disjSum.mp (hx' a ha))).1
      have hle : I.card ≤ 1 := Finset.card_le_one.mpr
        fun a ha c hc => (h a ha).symm.trans (h c hc)
      omega

private def row19 (i : Fin 4) : Finset (Fin 19) :=
  univ.filter fun x => x.val < 18 ∧
    (x.val < min (5*i.val) 13 ∨ x.val ≥ min (5*i.val) 13 + 5)

private def row22 (i : Fin 4) : Finset (Fin 22) :=
  univ.filter fun x => x.val < 20 ∧
    (x.val < 5*i.val ∨ x.val ≥ 5*i.val + 5)

private def row43 (i : Fin 7) : Finset (Fin 43) :=
  univ.filter fun x => x.val < min (7*i.val) 36 ∨ x.val ≥ min (7*i.val) 36 + 7

private def blocks19 := univ.image row19
private def blocks22 := univ.image row22
private def blocks43 := univ.image row43

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem four110 :
    ∃ S ⊆ family 19 13 23, S.card = 4 ∧ (S.biUnion id).card = 110 ∧
      ¬ ∃ x, ∀ e ∈ S, x ∈ e :=
  realize (k:=13) (u:=18) (p:=4) 23 blocks19
    (by simp only [blocks19, Finset.forall_mem_image, Finset.mem_univ, true_implies]; decide)
    (by decide) (by decide) (by decide)
    (by simp only [blocks19, Finset.forall_mem_image, Finset.mem_univ, true_implies]; decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem four104 :
    ∃ S ⊆ family 22 15 21, S.card = 4 ∧ (S.biUnion id).card = 104 ∧
      ¬ ∃ x, ∀ e ∈ S, x ∈ e :=
  realize (k:=15) (u:=20) (p:=4) 21 blocks22
    (by simp only [blocks22, Finset.forall_mem_image, Finset.mem_univ, true_implies]; decide)
    (by decide) (by decide) (by decide)
    (by simp only [blocks22, Finset.forall_mem_image, Finset.mem_univ, true_implies]; decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem seven43 :
    ∃ S ⊆ family 43 36 0, S.card = 7 ∧ (S.biUnion id).card = 43 ∧
      ¬ ∃ x, ∀ e ∈ S, x ∈ e :=
  realize (k:=36) (u:=43) (p:=7) 0 blocks43
    (by simp only [blocks43, Finset.forall_mem_image, Finset.mem_univ, true_implies]; decide)
    (by decide) (by decide) (by decide)
    (by simp only [blocks43, Finset.forall_mem_image, Finset.mem_univ, true_implies]; decide)

end Rank36Witnesses

#print axioms Rank36Witnesses.four110
#print axioms Rank36Witnesses.four104
#print axioms Rank36Witnesses.seven43
