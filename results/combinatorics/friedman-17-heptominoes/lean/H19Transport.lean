import H19Probe

namespace F17.H19Transport
open Friedman17.Witness

theorem act_inj (a : Orient) (d : Point) : Function.Injective (act a d) := by
  intro S T h
  have hi := congrArg (act (invO a) (negate (rot (invO a) d))) h
  simp only [inverse_act] at hi
  exact hi

theorem act_disjoint (a : Orient) (d : Point) {S T : Shape} (h : Disjoint S T) :
    Disjoint (act a d S) (act a d T) := by
  unfold act
  exact (Finset.disjoint_image (acting_injective a d)).mpr h

theorem atleast_on_act {F P : Shape} {k : ℕ} (h : AtLeast F P k) (a : Orient)
    (d : Point) : AtLeast (act a d F) P k := by
  obtain ⟨T,hcard,hdis,hT⟩ := h
  refine ⟨T.image (act a d), (Finset.card_image_of_injective _ (act_inj a d)).trans hcard, ?_,?_⟩
  · intro V hV W hW hVW
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hV
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hW
    exact act_disjoint a d (hdis hx hy (fun e => hVW (congrArg _ e)))
  · intro V hV
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hV
    exact ⟨Finset.image_mono (f := fun p => shift d (rot a p)) (hT x hx).1,
      Bridge.congruent_transitive (hT x hx).2 ⟨a,d,rfl⟩⟩

theorem atleast_frame_congruent {F G P : Shape} {k : ℕ} (h : Congruent F G) :
    AtLeast F P k ↔ AtLeast G P k := by
  constructor
  · intro hF
    obtain ⟨a,d,rfl⟩ := h
    exact atleast_on_act hF a d
  · intro hG
    obtain ⟨a,d,rfl⟩ := Bridge.congruent_symmetry h
    exact atleast_on_act hG a d

theorem exact_frame_congruent {F G P : Shape} {k : ℕ} (h : Congruent F G) :
    ExactPack F P k ↔ ExactPack G P k := by
  simp only [ExactPack]
  exact and_congr (atleast_frame_congruent h) (not_congr (atleast_frame_congruent h))

theorem distinguishing_frame_congruent {F G P : Shape} {k : ℕ} (h : Congruent F G)
    (hF : Distinguishing F P k) : Distinguishing G P k := by
  obtain ⟨hf,hp,hmax,hu⟩ := hF
  exact ⟨congruent_connected hf h,hp,(exact_frame_congruent h).mp hmax,
    fun Q hQ hx => hu Q hQ ((exact_frame_congruent h).mpr hx)⟩

/-- An area-19 frame with three disjoint six-cell placements consists exactly
of their occupied cells and one unused cell. -/
theorem one_filler {F D : Shape} (hF : F.card = 19) (hD : D.card = 6)
    (h : AtLeast F D 3) :
    ∃ (T : Finset Shape) (p : Point), T.card = 3 ∧ DisjointFamily T ∧
      (∀ Q ∈ T, Q ⊆ F ∧ Congruent D Q) ∧
      p ∉ T.biUnion id ∧ insert p (T.biUnion id) = F := by
  classical
  obtain ⟨T,hT,hdis,hpack⟩ := h
  let S := T.biUnion id
  have hsub : S ⊆ F := by
    intro q hq
    obtain ⟨Q,hQ,hqQ⟩ := Finset.mem_biUnion.mp hq
    exact (hpack Q hQ).1 hqQ
  have hcard : S.card = 18 := by
    change (T.biUnion id).card = 18
    rw [Finset.card_biUnion (by intro a ha b hb hne; exact hdis ha hb hne)]
    change ∑ Q ∈ T, Q.card = 18
    rw [Finset.sum_congr rfl (fun Q hQ => (congruent_card (hpack Q hQ).2).symm.trans hD)]
    simp [hT]
  have hdiff : (F \ S).card = 1 := by
    rw [Finset.card_sdiff hsub,hF,hcard]
  obtain ⟨q,hq⟩ := Finset.card_eq_one.mp hdiff
  have hq' : q ∈ F \ S := by rw [hq]; simp
  have used := (Finset.mem_sdiff.mp hq').2
  refine ⟨T,q,hT,hdis,hpack,used,?_⟩
  apply Finset.eq_of_subset_of_card_le (Finset.insert_subset (Finset.mem_sdiff.mp hq').1 hsub)
  rw [Finset.card_insert_of_not_mem used,hcard,hF]

#print axioms distinguishing_frame_congruent
#print axioms one_filler

end F17.H19Transport
