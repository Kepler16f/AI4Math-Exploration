import Rank36Swap
import Rank36Critical

namespace Rank36
open Finset
variable {α : Type*} [DecidableEq α] {F : Set (Finset α)}

/-- Complete two prescribed distinct-pivot companions to a full star.
The prescribed edges are not chosen after any later re-centering. -/
theorem complete_prescribed_pair (u : Uniform F) (l : Local F) (av : Avoids F)
    {A B C D : Finset α} (aF : A ∈ F) (bF : B ∈ F) (cF : C ∈ F) (dF : D ∈ F)
    (minimum : (A ∩ B).card = 8) (c : (A ∩ B ∩ C).card = 1)
    (d : (A ∩ B ∩ D).card = 1) (sep : Disjoint (A ∩ B ∩ C) (A ∩ B ∩ D)) :
    ∃ E : Fin 8 → Finset α, Star F A B E ∧ ∃ i j, i ≠ j ∧ E i = C ∧ E j = D := by
  classical
  obtain ⟨x,hx⟩ := card_eq_one.mp c
  obtain ⟨y,hy⟩ := card_eq_one.mp d
  have xp : x ∈ A ∩ B := inter_subset_left (show x ∈ A ∩ B ∩ C by rw [hx]; simp)
  have yp : y ∈ A ∩ B := inter_subset_left (show y ∈ A ∩ B ∩ D by rw [hy]; simp)
  have ne : x ≠ y := by
    intro same
    apply disjoint_left.mp sep (show x ∈ A ∩ B ∩ C by rw [hx]; simp)
    rw [same,hy]
    simp
  let e := Finset.equivFinOfCardEq minimum
  have choice : ∀ t : Fin 8, ∃ G ∈ F, A ∩ B ∩ G = {(e.symm t).val} ∧
      ((e.symm t).val = x → G = C) ∧ ((e.symm t).val = y → G = D) := by
    intro t
    by_cases tx : (e.symm t).val = x
    · exact ⟨C,cF,by simpa [tx] using hx,fun _ ↦ rfl,fun ty ↦ (ne (tx.symm.trans ty)).elim⟩
    · by_cases ty : (e.symm t).val = y
      · exact ⟨D,dF,by simpa [ty] using hy,fun h ↦ (tx h).elim,fun _ ↦ rfl⟩
      · obtain ⟨G,gF,hg⟩ := singleton_through u l av aF bF minimum (e.symm t).property
        exact ⟨G,gF,hg,fun h ↦ (tx h).elim,fun h ↦ (ty h).elim⟩
  let E := fun t => Classical.choose (choice t)
  have spec (t) : E t ∈ F ∧ A ∩ B ∩ E t = {(e.symm t).val} ∧
      ((e.symm t).val = x → E t = C) ∧ ((e.symm t).val = y → E t = D) :=
    Classical.choose_spec (choice t)
  refine ⟨E,⟨fun t ↦ (spec t).1, ?_, ?_⟩, e ⟨x,xp⟩, e ⟨y,yp⟩, ?_, ?_, ?_⟩
  · intro t
    rw [(spec t).2.1,card_singleton]
  · intro i j ij
    rw [(spec i).2.1,(spec j).2.1]
    apply disjoint_left.mpr
    intro z zi zj
    exact ij (e.symm.injective (Subtype.ext ((mem_singleton.mp zi).symm.trans (mem_singleton.mp zj))))
  · intro h
    exact ne (congrArg Subtype.val (e.injective h))
  · exact (spec _).2.2.1 (by simp)
  · exact (spec _).2.2.2 (by simp)

/-- The mathematical parts of satfive: synchronization with an avoiding edge,
while keeping both prescribed rows fixed. The first three conclusions imply
the satfour tests, by choosing the avoiding edge or a second companion. -/
theorem transfer_gates (u : Uniform F) (l : Local F) (av : Avoids F)
    {A B R G C D : Finset α} (aF : A ∈ F) (bF : B ∈ F) (rF : R ∈ F) (gF : G ∈ F)
    (cF : C ∈ F) (dF : D ∈ F) (minimum : (A ∩ B).card = 8)
    (hc : (A ∩ B ∩ C).card = 1) (hd : (A ∩ B ∩ D).card = 1)
    (separate : Disjoint (A ∩ B ∩ C) (A ∩ B ∩ D))
    (tight : 7 + 2 * (A ∩ B ∩ R).card = (A ∩ R).card + (B ∩ R).card)
    (avoiding : Disjoint G (((A ∩ R) ∪ (B ∩ R)) \ (A ∩ B ∩ R))) :
    (R ∩ G).card = 8 ∧ (R ∩ G ∩ C).card = 1 ∧ (R ∩ G ∩ D).card = 1 ∧
    Disjoint (R ∩ G ∩ C) (R ∩ G ∩ D) ∧
    (R ∩ C).card = 8 ∧ (R ∩ D).card = 8 ∧
    (G ∩ C).card = 8 ∧ (G ∩ D).card = 8 := by
  obtain ⟨E,st,i,j,ij,ic,jd⟩ := complete_prescribed_pair u l av aF bF cF dF minimum hc hd separate
  obtain ⟨h,st',_⟩ := saturationTransfer u l av aF bF rF gF minimum st tight avoiding
  have sc := st'.2.1 i
  have sd := st'.2.1 j
  have ss := st'.2.2 i j ij
  rw [ic] at sc
  rw [jd] at sd
  rw [ic,jd] at ss
  obtain ⟨rc,gc⟩ := companion_size u l av rF gF cF sc
  obtain ⟨rd,gd⟩ := companion_size u l av rF gF dF sd
  exact ⟨h,sc,sd,ss,rc,rd,gc,gd⟩

end Rank36

#print axioms Rank36.transfer_gates
