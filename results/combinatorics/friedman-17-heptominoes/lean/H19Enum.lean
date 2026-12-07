import Witness
import Assembly

/-!
# Exhaustive enumeration of connected frames from disjoint donors

The contact step is supplied as a computable function, with its completeness as the
only hypothesis. A frame of area 19 with three disjoint copies of a hexomino is a
connected partition into three donor objects and one singleton. We use the contact
graph of the partition to extend from one fixed rooted donor, in one of the three
words DDS, DSD, SDD.
-/

namespace F17.H19Enum

open Friedman17.Witness Relation
open F17.Assembly

/-- The interpretation of a word bit is donor/extra singleton. -/
def piece (D : Shape) (b : Bool) : Shape := if b then D else {(0, 0)}

/-- Extend every partial frame by a touching disjoint copy of the selected piece. -/
def advance (attach : Shape → Shape → List Shape) (D : Shape)
    (family : List Shape) (b : Bool) : List Shape :=
  family.flatMap (fun p => attach p (piece D b))

/-- A forward computation from the fixed donor, using a supplied attachment operation. -/
def runWord (attach : Shape → Shape → List Shape) (D : Shape)
    (word : List Bool) : List Shape :=
  word.foldl (advance attach D) [D]

/-- Every possible order of two further donors and one singleton. -/
def words19 : List (List Bool) :=
  [[true, true, false], [true, false, true], [false, true, true]]

/-- The finite rooted-frame candidate list. Duplicates are harmless. -/
def framesFor (attach : Shape → Shape → List Shape) (D : Shape) : List Shape :=
  words19.flatMap (runWord attach D)

def AttachComplete (attach : Shape → Shape → List Shape) : Prop :=
  ∀ {p q r : Shape}, Congruent q r → Disjoint p r →
    (∃ a ∈ p, ∃ b ∈ r, Adj a b) → p ∪ r ∈ attach p q

theorem runWord_snoc (attach : Shape → Shape → List Shape) (D : Shape) (w : List Bool)
    (b : Bool) : runWord attach D (w ++ [b]) =
      advance attach D (runWord attach D w) b := by
  simp [runWord, List.foldl_append]

private theorem seed_cell (p : Point) : Congruent ({(0,0)} : Shape) {p} := by
  refine ⟨unitO, p, ?_⟩
  simp [act, shift]

private theorem route_word_of_assembly
    {attach : Shape → Shape → List Shape} (hattach : AttachComplete attach)
    {D : Shape} {S I T : Finset Shape} (hDS : D ∈ S)
    (hdisj : ∀ {U Z : Shape}, U ∈ I → Z ∈ I → U ≠ Z → Disjoint U Z)
    (hc : ∀ U ∈ I, U ∈ S → Congruent D U)
    (hs : ∀ U ∈ I, U ∉ S → ∃ p : Point, U = {p})
    (path : ReflTransGen (AdjacentInsert I (ObjectAdjacent id Adj)) {D} T) :
    T ⊆ I → ∃ w, T.biUnion id ∈ runWord attach D w ∧
      w.length + 1 = T.card ∧ w.count true + 1 = (T.filter (· ∈ S)).card := by
  induction path with
  | refl =>
      intro _
      refine ⟨[], ?_, by simp, ?_⟩
      · simp [runWord]
      · simp [Finset.filter_singleton, hDS]
  | @tail U V _ hUV ih =>
      intro hVI
      obtain ⟨z, hzI, hzU, j, hjU, hjz, rfl⟩ := hUV
      have hUI : U ⊆ I := fun _ hu => hVI (Finset.mem_insert_of_mem hu)
      obtain ⟨w, hw, hwl, hwc⟩ := ih hUI
      obtain ⟨_, a, ha, b, hb, hab⟩ := hjz
      have ha' : a ∈ U.biUnion id := Finset.mem_biUnion.mpr ⟨j, hjU, ha⟩
      have hdis : Disjoint (U.biUnion id) z := by
        apply Finset.disjoint_left.mpr
        intro p hp hpz
        obtain ⟨u, hu, hpu⟩ := Finset.mem_biUnion.mp hp
        exact Finset.disjoint_left.mp
          (hdisj (hUI hu) hzI (fun eq => hzU (eq ▸ hu))) hpu hpz
      let e := decide (z ∈ S)
      have he : Congruent (piece D e) z := by
        by_cases hz : z ∈ S
        · simpa [e, piece, hz] using hc z hzI hz
        · obtain ⟨p, hp⟩ := hs z hzI hz
          have ef : e = false := by simp [e, hz]
          rw [ef, hp]
          exact seed_cell p
      refine ⟨w ++ [e], ?_, ?_, ?_⟩
      · rw [runWord_snoc]
        apply List.mem_flatMap.mpr
        refine ⟨U.biUnion id, hw, ?_⟩
        rw [Finset.biUnion_insert, Finset.union_comm]
        exact hattach he hdis ⟨a, ha', b, hb, hab⟩
      · rw [Finset.card_insert_of_not_mem hzU]
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      · by_cases hz : z ∈ S
        · have hn : z ∉ U.filter (· ∈ S) := fun hz' => hzU (Finset.mem_filter.mp hz').1
          simpa [e, hz, List.count_append, Finset.filter_insert,
            Finset.card_insert_of_not_mem hn] using congrArg (fun n : ℕ => n + 1) hwc
        · simpa [e, hz, List.count_append, Finset.filter_insert] using hwc

private theorem count_words19 {w : List Bool} (hl : w.length = 3) (ht : w.count true = 2) :
    w ∈ words19 := by
  obtain ⟨a,b,c,rfl⟩ := List.length_eq_three.mp hl
  cases a <;> cases b <;> cases c <;> simp_all [words19]

private theorem adj_symm {p q : Point} (h : Adj p q) : Adj q p := by
  rcases h with ⟨h,h'⟩ | ⟨h,h'⟩
  · exact Or.inl ⟨h.symm,h'.symm⟩
  · exact Or.inr ⟨h.symm,h'.symm⟩

private theorem exists_root_path {F : Shape} (h : Connected F) :
    ∃ q, ConnectedTo F Adj q := by
  induction h with
  | single p => exact ⟨p, connectedTo_singleton Adj p⟩
  | @add S p hS hp ha ih =>
      obtain ⟨q,hq⟩ := ih
      obtain ⟨r,hr,hpr⟩ := ha
      exact ⟨q, connectedTo_insert hq hr (adj_symm hpr)⟩

private theorem connected_rooted {F : Shape} (hF : Connected F) {p : Point} (hp : p ∈ F) :
    ConnectedTo F Adj p := by
  obtain ⟨q, hq⟩ := exists_root_path hF
  have hsym : Symmetric (Within F Adj) := fun _ _ ⟨a,b,c⟩ =>
    ⟨b,a,adj_symm c⟩
  exact ⟨hp, fun x hx => ((hq.2 p hp).symmetric hsym).trans (hq.2 x hx)⟩

/-- An already rooted donor packing, with sole remaining cell `p`, belongs to
the finite candidate list. -/
theorem rooted_frame_mem
    {attach : Shape → Shape → List Shape} (hattach : AttachComplete attach)
    {D F : Shape} {S : Finset Shape} {p : Point}
    (hD : D.Nonempty) (hF : Connected F) (hDS : D ∈ S)
    (hcard : S.card = 3) (hdis : DisjointFamily S)
    (hc : ∀ U ∈ S, Congruent D U)
    (hp : p ∉ S.biUnion id) (hcover : F = insert p (S.biUnion id)) :
    F ∈ framesFor attach D := by
  let extra : Shape := {p}
  let I := insert extra S
  have hnot : extra ∉ S := fun hex => hp (Finset.mem_biUnion.mpr ⟨extra, hex, by simp [extra]⟩)
  have hIS : S ⊆ I := fun _ h => Finset.mem_insert_of_mem h
  have hDI : D ∈ I := hIS hDS
  have hVI : F = I.biUnion id := by
    rw [hcover, show I = insert extra S from rfl, Finset.biUnion_insert]
    ext x
    simp [extra]
  have hSep (z : Shape) (hz : z ∈ S) : Disjoint extra z := by
    apply Finset.disjoint_left.mpr
    intro q hq hqz
    have he : q = p := by simpa [extra] using hq
    subst q
    exact hp (Finset.mem_biUnion.mpr ⟨z, hz, hqz⟩)
  have hIdis : ∀ {i j : Shape}, i ∈ I → j ∈ I → i ≠ j → Disjoint i j := by
    intro i j hi hj hne
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (hne rfl).elim
      · exact hSep j hj
    · rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (hSep i hi).symm
      · exact hdis hi hj hne
  have hne (z : Shape) (hz : z ∈ I) : z.Nonempty := by
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ⟨p, by simp [extra]⟩
    · obtain ⟨a,t,rfl⟩ := hc z hz
      exact hD.image _
  obtain ⟨root, hroot⟩ := hD
  have hrootF : root ∈ F := by
    rw [hVI]
    exact Finset.mem_biUnion.mpr ⟨D,hDI,hroot⟩
  have path := frame_assembly_complete_of_partition (cells := id)
    (connected_rooted hF hrootF) hVI hIdis hne hDI hroot
  obtain ⟨w, hw, hl, ht⟩ := route_word_of_assembly hattach hDS hIdis
    (fun z _ h => hc z h)
    (fun z hz hzs => ⟨p, (Finset.mem_insert.mp hz).resolve_right hzs⟩)
    path Finset.Subset.rfl
  have hIcard : I.card = 4 := by rw [show I = insert extra S from rfl,
    Finset.card_insert_of_not_mem hnot, hcard]
  have hIfilt : I.filter (· ∈ S) = S := by
    ext z
    exact ⟨fun hz => (Finset.mem_filter.mp hz).2, fun hz => Finset.mem_filter.mpr ⟨hIS hz, hz⟩⟩
  rw [hIcard] at hl
  rw [hIfilt, hcard] at ht
  exact List.mem_flatMap.mpr ⟨w, count_words19 (by omega) (by omega), hVI ▸ hw⟩

private theorem congruent_transitive {P Q R : Shape} (h : Congruent P Q)
    (h' : Congruent Q R) : Congruent P R := by
  obtain ⟨a,t,rfl⟩ := h
  obtain ⟨b,u,rfl⟩ := h'
  refine ⟨compO b a, shift u (rot b t), ?_⟩
  simp only [act, Finset.image_image]
  congr 1
  funext p
  simp only [Function.comp_apply]
  rw [← rot_comp, rot_shift]
  apply Prod.ext <;> simp [shift, add_assoc]

private theorem act_shape_injective (a : Orient) (t : Point) :
    Function.Injective (act a t) := by
  intro A B h
  simpa only [inverse_act] using congrArg (act (invO a) (negate (rot (invO a) t))) h

private theorem subset_act {A B : Shape} (a : Orient) (t : Point) (h : A ⊆ B) :
    act a t A ⊆ act a t B := Finset.image_subset_image h

private theorem disjoint_act {A B : Shape} (a : Orient) (t : Point) (h : Disjoint A B) :
    Disjoint (act a t A) (act a t B) := by
  apply Finset.disjoint_left.mpr
  intro p hA hB
  obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hA
  obtain ⟨y,hy,he'⟩ := Finset.mem_image.mp hB
  have hxy : x = y := acting_injective a t (he.trans he'.symm)
  exact Finset.disjoint_left.mp h hx (hxy.symm ▸ hy)

/-- Coordinate normalization: in any connected area-19 frame packing three
copies of a hexomino `D`, move one donor exactly onto `D`.
Following the connected quotient path then places the frame in `framesFor`.
No geometric data, test output, or assumed enumeration bound enters this proof. -/
theorem candidate_of_three_donors
    {attach : Shape → Shape → List Shape} (hattach : AttachComplete attach)
    {D F : Shape} (hD : D.card = 6) (hF : Connected F) (harea : F.card = 19)
    (hpack : AtLeast F D 3) :
    ∃ G ∈ framesFor attach D, Congruent F G := by
  obtain ⟨S, hsc, hdis, hS⟩ := hpack
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨root, hr⟩ := hSne
  obtain ⟨a,t,hroot⟩ := (hS root hr).2
  let b := invO a
  let u := negate (rot b t)
  let G := act b u F
  let W := S.image (act b u)
  have hDG : act b u root = D := by rw [← hroot]; exact inverse_act a t D
  have hDW : D ∈ W := Finset.mem_image.mpr ⟨root, hr, hDG⟩
  have hWc : W.card = 3 := by
    rw [show W = S.image (act b u) from rfl,
      Finset.card_image_of_injective _ (act_shape_injective b u), hsc]
  have hGconn : Connected G := act_connected b u hF
  have hGcard : G.card = 19 := (card_act b u F).trans harea
  have hWdis : DisjointFamily W := by
    intro A hA B hB hn
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (show A ∈ W from hA)
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp (show B ∈ W from hB)
    exact disjoint_act b u (hdis hx hy (fun he => hn (congrArg (act b u) he)))
  have hWinside (A : Shape) (hA : A ∈ W) : A ⊆ G := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hA
    exact subset_act b u (hS x hx).1
  have hWcong (A : Shape) (hA : A ∈ W) : Congruent D A := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hA
    exact congruent_transitive (hS x hx).2 ⟨b,u,rfl⟩
  let U := W.biUnion id
  have hUin : U ⊆ G := by
    intro x hx
    obtain ⟨A, hA, hxA⟩ := Finset.mem_biUnion.mp hx
    exact hWinside A hA hxA
  have hUcard : U.card = 18 := by
    calc
      U.card = ∑ A ∈ W, A.card := Finset.card_biUnion hWdis
      _ = ∑ _A ∈ W, (6 : ℕ) := by
        apply Finset.sum_congr rfl
        intro A hA
        exact (congruent_card (hWcong A hA)).symm.trans hD
      _ = 18 := by simp [hWc]
  have hrem : (G \ U).card = 1 := by rw [Finset.card_sdiff hUin, hGcard, hUcard]
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp hrem
  have hp' : p ∈ G \ U := by rw [hp]; simp
  have hcover : G = insert p U := by
    ext x
    constructor
    · intro hx
      by_cases hxu : x ∈ U
      · exact Finset.mem_insert_of_mem hxu
      · have ht : x ∈ G \ U := Finset.mem_sdiff.mpr ⟨hx,hxu⟩
        rw [hp] at ht
        exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp ht))
    · intro hx
      rcases Finset.mem_insert.mp hx with rfl | hxu
      · exact (Finset.mem_sdiff.mp hp').1
      · exact hUin hxu
  have hDne : D.Nonempty := Finset.card_pos.mp (by omega)
  exact ⟨G, rooted_frame_mem hattach hDne hGconn hDW hWc hWdis hWcong
    (Finset.mem_sdiff.mp hp').2 hcover, ⟨b,u,rfl⟩⟩

#print axioms rooted_frame_mem
#print axioms candidate_of_three_donors

end F17.H19Enum
