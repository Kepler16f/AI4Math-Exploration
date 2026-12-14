import Rank36Base

namespace Rank36
open Finset
variable {α : Type*} [DecidableEq α] {F : Set (Finset α)}

/-- The final four-edge contradiction on a saturated 22-point core.
Take five outside the fixed trace, split that trace into three quintets,
and replace each quintet in turn by the same five new points. -/
theorem full_core_false (u : Uniform F) (l : Local F) {W C : Finset α}
    (cF : C ∈ F) (w : W.card = 22) (c : (C ∩ W).card = 15)
    (all : ∀ H : Finset α, H ⊆ W → H.card = 15 → ∃ D ∈ F, D ∩ W = H)
    (no : ∀ D ∈ F, (D ∩ W).card = 15 → D ∩ W ≠ C ∩ W → C ∩ D ⊆ W) :
    False := by
  let K := C ∩ W
  have kW : K ⊆ W := inter_subset_right
  change K.card = 15 at c
  have kw := card_sdiff_add_card_eq_card kW
  obtain ⟨B,bsub,bc⟩ := exists_subset_card_eq (s := W \ K) (n := 5) (by omega)
  obtain ⟨P,psub,pc⟩ := exists_subset_card_eq (s := K) (n := 5) (by omega)
  have kp := card_sdiff_add_card_eq_card psub
  obtain ⟨Q,qsub,qc⟩ := exists_subset_card_eq (s := K \ P) (n := 5) (by omega)
  let R := (K \ P) \ Q
  have rsub : R ⊆ K := fun _ hx ↦ (mem_sdiff.mp (mem_sdiff.mp hx).1).1
  have rc : R.card = 5 := by
    have := card_sdiff_add_card_eq_card qsub
    unfold R
    omega
  have dis : Disjoint K B := disjoint_left.mpr fun _ hK hB ↦ (mem_sdiff.mp (bsub hB)).2 hK
  have bw : B ⊆ W := fun _ h ↦ (mem_sdiff.mp (bsub h)).1
  have rep (J : Finset α) (sub : J ⊆ K) (jc : J.card = 5) :
      ∃ D ∈ F, D ∩ W = (K \ J) ∪ B ∧ C ∩ D ⊆ W ∧ (D \ W).card = 21 := by
    have sub' : K \ J ⊆ K := fun _ hx ↦ (mem_sdiff.mp hx).1
    have card : ((K \ J) ∪ B).card = 15 := by
      rw [card_union_of_disjoint (Disjoint.mono_left sub' dis)]
      have := card_sdiff_add_card_eq_card sub
      omega
    obtain ⟨D,dF,trace⟩ := all _ (union_subset (sub'.trans kW) bw) card
    have size : (D ∩ W).card = 15 := trace ▸ card
    have ne : D ∩ W ≠ K := by
      obtain ⟨x,xb⟩ := card_pos.mp (show 0 < B.card by omega)
      intro eq
      have xd : x ∈ D ∩ W := by rw [trace]; exact mem_union_right _ xb
      exact disjoint_left.mp dis (eq ▸ xd) xb
    refine ⟨D,dF,trace,no D dF size ne,?_⟩
    have := card_sdiff_add_card_inter D W
    have := u D dF
    omega
  obtain ⟨D,dF,dtrace,cd,dc⟩ := rep P psub pc
  obtain ⟨E,eF,etrace,_,ec⟩ := rep Q (fun _ h ↦ (mem_sdiff.mp (qsub h)).1) qc
  obtain ⟨G,gF,gtrace,_,gc⟩ := rep R rsub rc
  let S := ({C,D,E,G} : Finset (Finset α))
  have sF : ∀ A ∈ S, A ∈ F := by
    simpa [S] using And.intro cF (And.intro dF (And.intro eF gF))
  have sn : S.Nonempty := ⟨C,by simp [S]⟩
  have sc : S.card ≤ 7 := by
    have := card_insert_le C ({D,E,G} : Finset (Finset α))
    have := card_insert_le D ({E,G} : Finset (Finset α))
    have := card_insert_le E ({G} : Finset (Finset α))
    have := card_singleton G
    unfold S
    omega
  have cover : (S.biUnion id) ∩ W ⊆ K ∪ B := by
    intro x hx
    obtain ⟨hU,hw⟩ := mem_inter.mp hx
    obtain ⟨A,ha,hx⟩ := mem_biUnion.mp hU
    have ht : x ∈ A ∩ W := mem_inter.mpr ⟨hx,hw⟩
    simp only [S,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl
    · exact mem_union_left _ ht
    · rw [dtrace] at ht
      exact union_subset_union sdiff_subset Subset.rfl ht
    · rw [etrace] at ht
      exact union_subset_union sdiff_subset Subset.rfl ht
    · rw [gtrace] at ht
      exact union_subset_union sdiff_subset Subset.rfl ht
  have bound : (S.biUnion id).card ≤ 105 := by
    have inner := (card_le_card cover).trans (card_union_le K B)
    have outer : ((S.biUnion id) \ W).card ≤ 84 := by
      have cc : (C \ W).card = 21 := by
        have hw := card_sdiff_add_card_inter C W
        change (C \ W).card + K.card = C.card at hw
        have := u C cF
        omega
      have hs : ((S.biUnion id) \ W) ⊆
          (C \ W) ∪ ((D \ W) ∪ ((E \ W) ∪ (G \ W))) := by
        intro x hx
        obtain ⟨hi,ho⟩ := mem_sdiff.mp hx
        obtain ⟨A,ha,xA⟩ := mem_biUnion.mp hi
        have sub : x ∈ A \ W := mem_sdiff.mpr ⟨xA,ho⟩
        simp only [S,mem_insert,mem_singleton] at ha
        simp only [mem_union]
        rcases ha with rfl|rfl|rfl|rfl
        · exact Or.inl sub
        · exact Or.inr (Or.inl sub)
        · exact Or.inr (Or.inr (Or.inl sub))
        · exact Or.inr (Or.inr (Or.inr sub))
      have := card_le_card hs
      have := card_union_le (C \ W) ((D \ W) ∪ ((E \ W) ∪ (G \ W)))
      have := card_union_le (D \ W) ((E \ W) ∪ (G \ W))
      have := card_union_le (E \ W) (G \ W)
      omega
    have := card_sdiff_add_card_inter (S.biUnion id) W
    omega
  obtain ⟨x,hx⟩ := l S sF sn sc bound
  have xc := hx C (by simp [S])
  have xd := hx D (by simp [S])
  have xe := hx E (by simp [S])
  have xg := hx G (by simp [S])
  have xw := cd (mem_inter.mpr ⟨xc,xd⟩)
  have xk : x ∈ K := mem_inter.mpr ⟨xc,xw⟩
  have xb : x ∉ B := disjoint_left.mp dis xk
  have avoid {J A : Finset α} (h : A ∩ W = (K \ J) ∪ B) (xa : x ∈ A) : x ∉ J := by
    have hx : x ∈ A ∩ W := mem_inter.mpr ⟨xa,xw⟩
    rw [h] at hx
    exact (mem_sdiff.mp ((mem_union.mp hx).resolve_right xb)).2
  exact avoid gtrace xg (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨xk,avoid dtrace xd⟩,avoid etrace xe⟩)

end Rank36

#print axioms Rank36.full_core_false
