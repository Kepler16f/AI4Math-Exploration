import HepAssembly
import HepExist

namespace F17.HepReservoir

open Friedman17.Witness Friedman17.Exist Friedman17.HepExist
open HepAssembly Relation

def Tiles (P : Shape) : Prop :=
  ∃ t : PlaneTiling P.card, ∀ a, Congruent P (t.tile a)

theorem tiles_transport {P Q : Shape} (h : Congruent P Q) (ht : Tiles P) : Tiles Q := by
  obtain ⟨t,ht⟩ := ht
  exact ⟨⟨t.tile,t.self_mem,t.coherent,fun a => (t.card_eq a).trans (congruent_card h),
    t.connected⟩,fun a => Bridge.congruent_transitive (Bridge.congruent_symmetry h) (ht a)⟩

theorem adj_eq : Adj = gridAdj := by
  funext a b
  apply propext
  unfold Adj gridAdj
  tauto

theorem connected_of_walk {S : Shape} (h : walkConnected gridAdj S) (hn : S.Nonempty) :
    Connected S := by
  obtain ⟨a,ha⟩ := hn
  apply (Bridge.connected_as_paths _).2
  refine ⟨a,ha,?_⟩
  intro b hb
  rw [adj_eq]
  exact h a ha b hb

def tr (d : Point) (S : Shape) : Shape := act unitO d S

@[simp] theorem tr_image (d : Point) (S : Shape) :
    tr d S = S.image (shift d) := by simp only [tr, act, rot_unit]

theorem tr_congruent (d : Point) (S : Shape) : Congruent S (tr d S) :=
  ⟨unitO,d,rfl⟩

theorem tr_inj (d : Point) : Function.Injective (tr d) := by
  intro S T h
  rw [tr_image,tr_image] at h
  apply Finset.image_injective _ h
  simpa only [rot_unit] using (acting_injective unitO d)

theorem tr_disjoint (d : Point) {S T : Shape} (h : Disjoint S T) :
    Disjoint (tr d S) (tr d T) := by
  rw [tr_image,tr_image]
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hz
  obtain ⟨y,hy,he'⟩ := Finset.mem_image.mp hz'
  have eq : x = y := by
    apply acting_injective unitO d
    simpa only [rot_unit] using he.trans he'.symm
  exact (Finset.disjoint_left.mp h) (eq ▸ hx) hy

theorem tr_subset {S T : Shape} (d : Point) (h : S ⊆ T) : tr d S ⊆ tr d T := by
  simp only [tr_image]
  exact Finset.image_mono (f := shift d) h

theorem tr_square {L : ℕ} (a b : Point) :
    tr (delta b a) (gridSquare L a) ⊆ gridSquare L b := by
  rw [tr_image]
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  rw [mem_gridSquare] at hy ⊢
  simp only [shift, delta, Prod.fst, Prod.snd]
  omega

theorem atleast_shift {S P : Shape} {n : ℕ} (hp : AtLeast S P n) (d : Point) :
    AtLeast (tr d S) P n := by
  classical
  obtain ⟨T,ht,hd,hc⟩ := hp
  refine ⟨T.image (tr d), (Finset.card_image_of_injective _ (tr_inj d)).trans ht, ?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    exact tr_disjoint d (hd hx hy (fun e => hab (congrArg _ e)))
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    exact ⟨tr_subset d (hc x hx).1, Bridge.congruent_transitive (hc x hx).2 (tr_congruent d _)⟩

theorem atleast_mono_area {S T P : Shape} {n : ℕ}
    (h : S ⊆ T) (hp : AtLeast S P n) : AtLeast T P n := by
  obtain ⟨U,hn,hd,hU⟩ := hp
  exact ⟨U,hn,hd,fun b hb => ⟨(hU b hb).1.trans h,(hU b hb).2⟩⟩

theorem atleast_mono_count {S P : Shape} {a b : ℕ}
    (h : a ≤ b) (hp : AtLeast S P b) : AtLeast S P a := by
  obtain ⟨T,ht,hd,hT⟩ := hp
  obtain ⟨U,hu,hu'⟩ := Finset.exists_subset_card_eq (s := T) (n := a) (by omega)
  exact ⟨U,hu',fun x hx y hy hne => hd (hu hx) (hu hy) hne,fun u hm => hT u (hu hm)⟩

/-- A nonempty region has a highest cell in its rightmost column. -/
theorem right_high (S : Shape) (hn : S.Nonempty) :
    ∃ a ∈ S, ∀ x ∈ S, x.1 ≤ a.1 ∧ (x.1 = a.1 → x.2 ≤ a.2) := by
  let C := S.image Prod.fst
  let m := C.max' (hn.image _)
  have hm : m ∈ C := Finset.max'_mem _ _
  obtain ⟨p,hp,hx⟩ := Finset.mem_image.mp hm
  let D := (S.filter fun x => x.1 = m).image Prod.snd
  have hD : D.Nonempty :=
    ⟨p.2, Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp,hx⟩,rfl⟩⟩
  let v := D.max' hD
  obtain ⟨a,ha,hy⟩ := Finset.mem_image.mp (Finset.max'_mem D hD)
  obtain ⟨haS,haX⟩ := Finset.mem_filter.mp ha
  refine ⟨a,haS,?_⟩
  intro x hx
  refine ⟨?_,?_⟩
  · rw [haX]
    exact Finset.le_max' C _ (Finset.mem_image_of_mem _ hx)
  · intro h
    rw [hy]
    exact Finset.le_max' D _ (Finset.mem_image.mpr
      ⟨x,Finset.mem_filter.mpr ⟨hx,h.trans haX⟩,rfl⟩)

theorem left_low (S : Shape) (hn : S.Nonempty) :
    ∃ b ∈ S, ∀ x ∈ S, b.1 ≤ x.1 ∧ (x.1 = b.1 → b.2 ≤ x.2) := by
  let C := S.image Prod.fst
  let m := C.min' (hn.image _)
  have hm : m ∈ C := Finset.min'_mem _ _
  obtain ⟨p,hp,hx⟩ := Finset.mem_image.mp hm
  let D := (S.filter fun x => x.1 = m).image Prod.snd
  have hD : D.Nonempty :=
    ⟨p.2, Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp,hx⟩,rfl⟩⟩
  let v := D.min' hD
  obtain ⟨a,ha,hy⟩ := Finset.mem_image.mp (Finset.min'_mem D hD)
  obtain ⟨haS,haX⟩ := Finset.mem_filter.mp ha
  refine ⟨a,haS,?_⟩
  intro x hx
  refine ⟨?_,?_⟩
  · rw [haX]
    exact Finset.min'_le C _ (Finset.mem_image_of_mem _ hx)
  · intro h
    rw [hy]
    exact Finset.min'_le D _ (Finset.mem_image.mpr
      ⟨x,Finset.mem_filter.mpr ⟨hx,h.trans haX⟩,rfl⟩)

/-- Attach a translated copy along a single exposed grid edge. -/
theorem translated_seam {R P : Shape} (hR : R.Nonempty) (hP : P.Nonempty) :
    ∃ A : Shape, ∃ a ∈ R, ∃ b ∈ A,
      Congruent P A ∧ Adj a b ∧ Disjoint R A ∧
      ∀ x ∈ R, ∀ y ∈ A, Adj x y → y = b := by
  obtain ⟨a,ha,hmax⟩ := right_high R hR
  obtain ⟨v,hv,hmin⟩ := left_low P hP
  let b : Point := (a.1+1,a.2)
  let d := delta b v
  let A := tr d P
  have hshift : shift d v = b := by simp [d, delta, shift]
  have hb : b ∈ A := by
    change b ∈ tr d P
    rw [tr_image]
    exact Finset.mem_image.mpr ⟨v,hv,hshift⟩
  have bound : ∀ y ∈ A, b.1 ≤ y.1 ∧ (y.1 = b.1 → b.2 ≤ y.2) := by
    intro y hy
    change y ∈ tr d P at hy
    rw [tr_image] at hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    have hz' := hmin z hz
    dsimp [shift, d, delta]
    omega
  refine ⟨A,a,ha,b,hb,tr_congruent d P,Or.inr ⟨rfl,Or.inr rfl⟩, ?_, ?_⟩
  · exact Finset.disjoint_left.mpr (fun {_} hx hy => by
      have h1 := (hmax _ hx).1
      have h2 := (bound _ hy).1
      dsimp [b] at h2
      omega)
  · intro x hx y hy he
    obtain ⟨hX,hhX⟩ := hmax x hx
    obtain ⟨hY,hhY⟩ := bound y hy
    have hbX : b.1 = a.1+1 := rfl
    have hbY : b.2 = a.2 := rfl
    rcases he with ⟨he,_⟩ | ⟨he,hx'|hx'⟩
    · omega
    · omega
    · have hxa : x.1 = a.1 := by omega
      have hyb : y.1 = b.1 := by omega
      exact Prod.ext hyb (by
        have l := hhX hxa
        have r := hhY hyb
        omega)

theorem insert_tile_pack {R A : Shape} {a : Point} {n : ℕ}
    (hA : a ∈ A) (hsep : Disjoint R A) (hpack : AtLeast R A n) :
    AtLeast (R ∪ A) A (n+1) := by
  classical
  obtain ⟨T,hT,hd,hTq⟩ := hpack
  have hn : A ∉ T := fun ha => (Finset.disjoint_left.mp hsep) ((hTq A ha).1 hA) hA
  refine ⟨insert A T, by rw [Finset.card_insert_of_not_mem hn,hT], ?_, ?_⟩
  · intro U hU V hV ne
    change U ∈ insert A T at hU
    change V ∈ insert A T at hV
    rw [Finset.mem_insert] at hU hV
    rcases hU with eU|hUt
    · subst U
      exact Disjoint.mono_right (hTq V (hV.resolve_left (Ne.symm ne))).1 hsep.symm
    · rcases hV with eV|hVt
      · subst V
        exact Disjoint.mono_left (hTq U hUt).1 hsep
      · exact hd hUt hVt ne
  · intro U hu
    rcases Finset.mem_insert.mp hu with rfl|hu
    · refine ⟨Finset.subset_union_right, ⟨unitO,(0,0),?_⟩⟩
      simp only [act,rot_unit]
      simpa [shift] using (Finset.image_id (s := A))
    · exact ⟨(hTq U hu).1.trans Finset.subset_union_left,(hTq U hu).2⟩

theorem congruent_on {P : Shape} {k : ℕ} (t : PlaneTiling k)
    (ht : ∀ a, Congruent P (t.tile a)) {U S : Shape} (h : U ∈ t.tilesOn S) :
    Congruent P U := by
  obtain ⟨a,_,_,rfl⟩ := t.mem_tilesOn.mp h
  exact ht a

theorem hasFrame_of_plane_tiling_seven {P : Shape} (hP : Connected P) (h7 : P.card = 7)
    (ht : Tiles P) (hsmall : ∀ Q : Shape, Connected Q → Q.card < 7 → Tiles Q) :
    ∃ F : Shape, ∃ n : ℕ, 0 < n ∧ F.card ≤ 5621 ∧ Distinguishing F P n := by
  classical
  obtain ⟨t,ht⟩ := ht
  obtain ⟨o,ho⟩ := plane_tiling_reservoir t 72 (by omega)
  have ho' : (t.tilesOn (gridSquare 72 o)).card ≤ 802 := by
    have h : 7 * (t.tilesOn (gridSquare 72 o)).card ≤ 72^2+6*72 := by
      calc
        _ = P.card * (t.tilesOn (gridSquare 72 o)).card := congrArg (fun x => x * _) h7.symm
        _ ≤ 72^2+(P.card-1)*72 := ho
        _ = _ := by omega
    omega
  let S := gridSquare 72 o
  let T := t.tilesOn S
  let R := T.biUnion id
  let n := T.card
  have hRS : S ⊆ R := t.subset_union_tilesOn S
  have hRn : R.Nonempty := (gridSquare_nonempty (by decide) o).mono hRS
  have hR : Connected R := connected_of_walk
    (t.connected_union_tilesOn (walkConnected_gridSquare 72 o)) hRn
  obtain ⟨A,a,ha,b,hb,hPA,hEdge,hsep,hcut⟩ := translated_seam hRn (connected_nonempty hP)
  have hAc : A.card = 7 := (congruent_card hPA).symm.trans h7
  have hRcard : R.card = P.card*n := t.card_union_tilesOn S
  have hFA : (R ∪ A).card = A.card*(n+1) := by
    rw [Finset.card_union_of_disjoint hsep,hRcard, ← congruent_card hPA,Nat.mul_add,Nat.mul_one]
  have hRP : AtLeast R P n := by
    refine ⟨T, rfl, t.tilesOn_pairwiseDisjoint S, ?_⟩
    intro U hU
    exact ⟨fun x hx => Finset.mem_biUnion.mpr ⟨U,hU,hx⟩,congruent_on t ht hU⟩
  have hpack := insert_tile_pack hb hsep (atleast_transport hPA hRP)
  have hsmall' : ∀ Q : Shape, Connected Q → Q.card < A.card → AtLeast (R ∪ A) Q (n+2) := by
    intro Q hQ hQsmall
    have hQc : Q.card < 7 := by omega
    obtain ⟨u,hu⟩ := hsmall Q hQ hQc
    obtain ⟨p,hp⟩ := heptomino_smaller_pack u hQc
    let U := containedTiles u 72 p
    have hU := containedTiles_spec u 72 p
    have hQpack : AtLeast (gridSquare 72 p) Q U.card := by
      refine ⟨U,rfl,hU.2,?_⟩
      intro V hV
      have hV' : V ∈ u.tilesOn (gridSquare 72 p) := (Finset.mem_filter.mp hV).1
      exact ⟨(hU.1 V hV).1,congruent_on u hu hV'⟩
    have hS : tr (delta o p) (gridSquare 72 p) ⊆ R ∪ A :=
      (tr_square p o).trans (hRS.trans Finset.subset_union_left)
    have hc : n + 2 ≤ U.card := by
      change n ≤ 802 at ho'
      change 804 ≤ U.card at hp
      omega
    exact atleast_mono_count hc (atleast_mono_area hS (atleast_shift hQpack (delta o p)))
  have hConnectedA := congruent_connected hP hPA
  have hd : Distinguishing (R ∪ A) A (n+1) :=
    distinguish_reservoir hR hConnectedA ha hb hEdge hsep hcut (by omega) hFA hpack hsmall'
  have harea : (R ∪ A).card ≤ 5621 := by
    rw [hFA,hAc]
    change n ≤ 802 at ho'
    omega
  exact ⟨R ∪ A,n+1,by omega,harea,distinguishing_transport (Bridge.congruent_symmetry hPA) hd⟩

#print axioms hasFrame_of_plane_tiling_seven

end F17.HepReservoir
