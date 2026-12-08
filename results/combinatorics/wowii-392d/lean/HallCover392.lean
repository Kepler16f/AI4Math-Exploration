import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Max

namespace Wow392d
open Finset

private theorem hallOn {V : Type*} [DecidableEq V] (S : Finset V)
    (F : V → Finset V)
    (h : ∀ U ⊆ S, U.card ≤ (U.biUnion F).card) :
    ∃ f : S → V, Function.Injective f ∧ ∀ x : S, f x ∈ F x := by
  classical
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' (fun x : S => F x)).mp
  intro U
  have hsub : U.image (fun x : S => x.val) ⊆ S := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := mem_image.mp hx
    exact y.property
  have hcard := h _ hsub
  rw [Finset.card_image_of_injective U Subtype.val_injective] at hcard
  convert hcard using 1
  congr 1
  ext x
  simp only [mem_biUnion, mem_image]
  constructor
  · rintro ⟨i, hi, hx⟩
    exact ⟨i.val, ⟨i, hi, rfl⟩, hx⟩
  · rintro ⟨_, ⟨i, hi, rfl⟩, hx⟩
    exact ⟨i, hi, hx⟩

/-- A bipartite cover with distinct neighbors outside the cover, one per cover
vertex. The matching is obtained by applying Hall on both shores of the cover. -/
theorem hallCover {V : Type*} [DecidableEq V] (L R : Finset V)
    (r : V → V → Prop) (hd : Disjoint L R) :
    ∃ D : Finset V, D ⊆ L ∪ R ∧
      (∀ l ∈ L, ∀ v ∈ R, r l v → l ∈ D ∨ v ∈ D) ∧
      ∃ f : D → V, Function.Injective f ∧
        ∀ x : D, f x ∈ L ∪ R ∧ f x ∉ D ∧ (r x (f x) ∨ r (f x) x) := by
  classical
  let N := fun U : Finset V => R.filter (fun v => ∃ l ∈ U, r l v)
  have hN (U : Finset V) (v : V) :
      v ∈ N U ↔ v ∈ R ∧ ∃ l ∈ U, r l v := mem_filter
  let defic : Finset V → Int := fun U => (U.card : Int) - (N U).card
  obtain ⟨A, ha, hmax⟩ := Finset.exists_max_image L.powerset defic
    ⟨∅, by simp⟩
  have haL : A ⊆ L := mem_powerset.mp ha
  let B := N A
  let C := L \ A
  have hbR : B ⊆ R := fun _ hv => ((hN _ _).mp hv).1
  have hcL : C ⊆ L := Finset.sdiff_subset
  have hdef (S : Finset V) (hS : S ⊆ L) :
      (S.card : Int) - (N S).card ≤ (A.card : Int) - B.card :=
    hmax S (mem_powerset.mpr hS)
  let F := fun l => (R \ B).filter (r l)
  have hF (U : Finset V) (hUC : U ⊆ C) :
      U.card ≤ (U.biUnion F).card := by
    have hAU : Disjoint A U := by
      rw [Finset.disjoint_left]
      exact fun x hx hy => (mem_sdiff.mp (hUC hy)).2 hx
    have hcard := Finset.card_union_of_disjoint hAU
    have hsplit : N (A ∪ U) = B ∪ U.biUnion F := by
      ext v
      rw [hN, mem_union]
      constructor
      · rintro ⟨hv, l, hl, h⟩
        by_cases hB : v ∈ B
        · exact Or.inl hB
        · right
          have hlU : l ∈ U := (mem_union.mp hl).resolve_left
            (fun hlA => hB ((hN A v).mpr ⟨hv, l, hlA, h⟩))
          exact mem_biUnion.mpr ⟨l, hlU, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hv, hB⟩, h⟩⟩
      · rintro (hB | hB)
        · obtain ⟨hv, l, hl, h⟩ := (hN A v).mp hB
          exact ⟨hv, l, mem_union_left _ hl, h⟩
        · obtain ⟨l, hl, h'l⟩ := mem_biUnion.mp hB
          obtain ⟨hv, h⟩ := mem_filter.mp h'l
          exact ⟨(mem_sdiff.mp hv).1, l, mem_union_right _ hl, h⟩
    have hdis : Disjoint B (U.biUnion F) := by
      rw [Finset.disjoint_left]
      intro v hv h
      obtain ⟨l, _, hl⟩ := mem_biUnion.mp h
      exact (mem_sdiff.mp (mem_filter.mp hl).1).2 hv
    have hm := hdef (A ∪ U) (union_subset haL (hUC.trans hcL))
    rw [hsplit, hcard, card_union_of_disjoint hdis] at hm
    omega
  let J := fun v => A.filter (fun l => r l v)
  have hJ (T : Finset V) (hTB : T ⊆ B) :
      T.card ≤ (T.biUnion J).card := by
    let K := T.biUnion J
    change T.card ≤ K.card
    have hkA : K ⊆ A := by
      intro l hl
      obtain ⟨_, _, h⟩ := mem_biUnion.mp hl
      exact (mem_filter.mp h).1
    have hsub : N (A \ K) ⊆ B \ T := by
      intro v hv
      obtain ⟨hvr, l, hl, he⟩ := (hN _ _).mp hv
      obtain ⟨hla, hlk⟩ := mem_sdiff.mp hl
      refine mem_sdiff.mpr ⟨(hN _ _).mpr ⟨hvr, l, hla, he⟩, ?_⟩
      intro hvt
      exact hlk (mem_biUnion.mpr ⟨v, hvt, mem_filter.mpr ⟨hla, he⟩⟩)
    have hn := card_le_card hsub
    have hb := card_sdiff_add_card_eq_card hTB
    have ha' := card_sdiff_add_card_eq_card hkA
    have hm := hdef (A \ K) (sdiff_subset.trans haL)
    omega
  obtain ⟨f, hfi, hf⟩ := hallOn C F hF
  obtain ⟨g, hgi, hg⟩ := hallOn B J hJ
  have hc (x : C) : f x ∈ R \ B ∧ r x (f x) := mem_filter.mp (hf x)
  have hb (x : B) : g x ∈ A ∧ r (g x) x := mem_filter.mp (hg x)
  have hbC {x : V} (h : x ∈ B) : x ∉ C := fun hC =>
    (Finset.disjoint_left.mp hd) (hcL hC) (hbR h)
  have hcB {x : V} (h : x ∈ C) : x ∉ B := fun hB => hbC hB h
  let D := C ∪ B
  let p : D → V := fun x =>
    if hx : x.val ∈ C then f ⟨x.val, hx⟩
    else g ⟨x.val, (mem_union.mp x.property).resolve_left hx⟩
  refine ⟨D, union_subset (hcL.trans subset_union_left) (hbR.trans subset_union_right), ?_, p, ?_, ?_⟩
  · intro l hl v hv he
    by_cases h : l ∈ A
    · exact Or.inr (mem_union_right _ ((hN _ _).mpr ⟨hv, l, h, he⟩))
    · exact Or.inl (mem_union_left _ (mem_sdiff.mpr ⟨hl, h⟩))
  · intro x y hxy
    change p x = p y at hxy
    by_cases hx : x.val ∈ C <;> by_cases hy : y.val ∈ C
    · simp only [p, dif_pos hx, dif_pos hy] at hxy
      exact Subtype.ext (congrArg (fun z : C => z.val) (hfi hxy))
    · simp only [p, dif_pos hx, dif_neg hy] at hxy
      have h1 := (mem_sdiff.mp (hc ⟨x.val, hx⟩).1).1
      have h2 := haL (hb ⟨y.val, (mem_union.mp y.property).resolve_left hy⟩).1
      exact False.elim ((Finset.disjoint_left.mp hd) h2 (hxy ▸ h1))
    · simp only [p, dif_neg hx, dif_pos hy] at hxy
      have h1 := (mem_sdiff.mp (hc ⟨y.val, hy⟩).1).1
      have h2 := haL (hb ⟨x.val, (mem_union.mp x.property).resolve_left hx⟩).1
      exact False.elim ((Finset.disjoint_left.mp hd) h2 (hxy.symm ▸ h1))
    · simp only [p, dif_neg hx, dif_neg hy] at hxy
      exact Subtype.ext (congrArg (fun z : B => z.val) (hgi hxy))
  · intro x
    by_cases hx : x.val ∈ C
    · simp only [p, dif_pos hx]
      obtain ⟨hv, he⟩ := hc ⟨x.val, hx⟩
      obtain ⟨hvR, hvB⟩ := mem_sdiff.mp hv
      refine ⟨mem_union_right _ hvR, ?_, Or.inl he⟩
      intro h
      rcases mem_union.mp h with h | h
      · exact (Finset.disjoint_left.mp hd) (hcL h) hvR
      · exact hvB h
    · simp only [p, dif_neg hx]
      obtain ⟨hvA, he⟩ := hb ⟨x.val, (mem_union.mp x.property).resolve_left hx⟩
      refine ⟨mem_union_left _ (haL hvA), ?_, Or.inr he⟩
      intro h
      rcases mem_union.mp h with h | h
      · exact (mem_sdiff.mp h).2 hvA
      · exact (Finset.disjoint_left.mp hd) (haL hvA) (hbR h)

end Wow392d
