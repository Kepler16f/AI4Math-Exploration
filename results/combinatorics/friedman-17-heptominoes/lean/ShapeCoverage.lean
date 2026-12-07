import Mathlib
import Assembly

namespace F17.ShapeCoverage

abbrev Cell := ℤ × ℤ
abbrev Shape := List Cell

def neighbors (p : Cell) : List Cell :=
  [(p.1+1,p.2), (p.1-1,p.2), (p.1,p.2+1), (p.1,p.2-1)]

def leCell (p q : Cell) : Bool := p.1 < q.1 || (p.1 == q.1 && p.2 ≤ q.2)

def ordered (s : Shape) : Shape := s.mergeSort leCell

def grow (s : Shape) : List Shape :=
  ((s.flatMap neighbors).filter fun p => !s.contains p).map fun p => ordered (p :: s)

def rooted : ℕ → List Shape
  | 0 => [[(0,0)]]
  | n+1 => ((rooted n).flatMap grow).dedup

theorem ordered_toFinset (s : Shape) : (ordered s).toFinset = s.toFinset := by
  ext p
  simpa only [List.mem_toFinset] using (List.mergeSort_perm s leCell).mem_iff

/-- Adjacent growth has an implementation-independent semantics. -/
inductive RootedAnimal : ℕ → Finset Cell → Prop
  | single : RootedAnimal 0 {(0,0)}
  | insert {n s a b} : RootedAnimal n s → a ∈ s → b ∈ neighbors a → b ∉ s →
      RootedAnimal (n+1) (insert b s)

theorem RootedAnimal.card {n A} (h : RootedAnimal n A) : A.card = n + 1 := by
  induction h with
  | single => decide
  | @insert n S a b _ _ _ hn ih => simp [Finset.card_insert_of_not_mem hn, ih]

theorem rooted_of_connected {A : Finset Cell}
    (h : Assembly.ConnectedTo A (fun a b => b ∈ neighbors a) (0,0)) :
    ∃ n, RootedAnimal n A := by
  suffices aux : ∀ {B : Finset Cell},
      Relation.ReflTransGen (Assembly.AdjacentInsert A (fun a b => b ∈ neighbors a))
        {(0,0)} B → ∃ n, RootedAnimal n B by
    exact aux (Assembly.connectedTo_iff_adjacent_insertion.mp h)
  intro B hp
  induction hp with
  | refl => exact ⟨0, RootedAnimal.single⟩
  | tail _ hs ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨b, _, hb, a, ha, hab, rfl⟩ := hs
    exact ⟨n+1, RootedAnimal.insert hn ha hab hb⟩

theorem rooted_complete {n A} (h : RootedAnimal n A) :
    ∃ s ∈ rooted n, s.toFinset = A := by
  induction h with
  | single => exact ⟨[(0,0)], by decide, by decide⟩
  | @insert n A a b h ha hb hn ih =>
    obtain ⟨s, hs, he⟩ := ih
    refine ⟨ordered (b :: s), ?_, ?_⟩
    · rw [rooted, List.mem_dedup, List.mem_flatMap]
      refine ⟨s, hs, ?_⟩
      unfold grow
      apply List.mem_map.mpr
      refine ⟨b, ?_, rfl⟩
      simp only [List.mem_filter, List.mem_flatMap, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not]
      exact ⟨⟨a, List.mem_toFinset.mp (he ▸ ha), hb⟩,
        fun hm => hn (he ▸ List.mem_toFinset.mpr hm)⟩
    · simp [ordered_toFinset, he]

def transforms : List (Cell → Cell) :=
  [id, fun (x,y) => (x,-y), fun (x,y) => (-x,y),
    fun (x,y) => (-x,-y), fun (x,y) => (y,x),
    fun (x,y) => (y,-x), fun (x,y) => (-y,x),
    fun (x,y) => (-y,-x)]

def orientations (s : Shape) : List Shape := transforms.map (fun g => s.map g)

def normalize (s : Shape) : Shape :=
  let minX := (s.map Prod.fst).min?.getD 0
  let minY := (s.map Prod.snd).min?.getD 0
  ordered (s.map fun (x,y) => (x-minX,y-minY))

def key (s : Shape) : Shape :=
  let candidates := (orientations s).map normalize
  candidates.foldl (fun a b => if List.lex b a (fun p q => leCell p q && p != q) then b else a) (normalize s)

theorem fold_select {α : Type} (cmp : α → α → Bool) (init : α) (xs : List α) :
    xs.foldl (fun a b => if cmp b a then b else a) init ∈ init :: xs := by
  induction xs generalizing init with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    split
    · exact List.mem_cons_of_mem _ (ih hd)
    · simpa only [List.mem_cons] using
        ((List.mem_cons.mp (ih init)).elim Or.inl (fun h => Or.inr (Or.inr h)) :
          _ = init ∨ _ = hd ∨ _ ∈ tl)

theorem normalization_provenance (s : Shape) :
    ∃ g ∈ transforms, normalize (s.map g) = key s := by
  have h : key s ∈ (normalize s) :: ((orientations s).map normalize) := fold_select _ _ _
  rcases List.mem_cons.mp h with h | h
  · exact ⟨id, by simp [transforms], by simpa using h.symm⟩
  · obtain ⟨a, ha, e⟩ := List.mem_map.mp h
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
    exact ⟨g, hg, e⟩

def countOrders : List Nat := (List.range 6).map fun n => (((rooted n).map key).dedup).length

theorem counts_through_six : countOrders = [1,1,2,5,12,35] := by native_decide

def atlasTargets : List Shape :=
  [[(0,0), (0,1), (0,2), (0,3), (0,4), (0,5)],
   [(0,0), (0,1), (0,2), (0,3), (1,0), (1,3)],
   [(0,0), (0,1), (0,2), (1,2), (1,3), (1,4)],
   [(0,0), (0,1), (1,1), (1,2), (2,2), (2,3)],
   [(0,0), (0,1), (1,1), (2,1), (3,1), (3,2)],
   [(0,0), (0,1), (0,2), (0,3), (0,4), (1,0)],
   [(0,0), (0,1), (0,2), (0,3), (1,0), (1,2)],
   [(0,0), (0,1), (0,2), (0,3), (1,0), (2,0)],
   [(0,0), (0,1), (0,2), (0,3), (1,3), (1,4)],
   [(0,0), (0,1), (0,2), (1,0), (1,2), (1,3)],
   [(0,0), (0,1), (0,2), (1,0), (1,2), (2,0)],
   [(0,0), (0,1), (0,2), (1,1), (1,2), (1,3)],
   [(0,0), (0,1), (0,2), (1,1), (2,1), (3,1)],
   [(0,0), (0,1), (0,2), (1,2), (1,3), (2,2)],
   [(0,0), (0,1), (0,2), (1,2), (1,3), (2,3)],
   [(0,0), (0,1), (0,2), (1,2), (2,2), (2,3)],
   [(0,0), (0,1), (1,1), (1,2), (1,3), (2,1)],
   [(0,0), (0,1), (1,1), (1,2), (1,3), (2,3)],
   [(0,0), (0,1), (1,1), (1,2), (2,0), (2,1)],
   [(0,0), (0,1), (1,1), (2,1), (2,2), (3,1)],
   [(0,1), (1,0), (1,1), (1,2), (1,3), (2,2)],
   [(0,0), (0,1), (0,2), (0,3), (0,4), (1,1)],
   [(0,0), (0,1), (0,2), (0,3), (0,4), (1,2)],
   [(0,0), (0,1), (0,2), (0,3), (1,1), (1,2)],
   [(0,0), (0,1), (0,2), (0,3), (1,1), (2,1)],
   [(0,0), (0,1), (0,2), (1,1), (2,0), (2,1)],
   [(0,0), (0,1), (1,1), (1,2), (1,3), (2,2)],
   [(0,0), (0,1), (1,1), (1,2), (2,1), (3,1)],
   [(0,1), (1,0), (1,1), (1,2), (1,3), (2,1)],
   [(0,0), (0,1), (0,2), (0,3), (1,0), (1,1)],
   [(0,0), (0,1), (0,2), (1,0), (1,1), (1,2)],
   [(0,0), (0,1), (0,2), (1,0), (1,1), (2,0)],
   [(0,0), (0,1), (0,2), (1,0), (1,1), (2,1)],
   [(0,0), (0,1), (1,0), (1,1), (1,2), (2,2)],
   [(0,0), (0,1), (1,0), (1,1), (1,2), (2,1)]]

def atlasKeys := atlasTargets.map key

theorem atlas_matches_enumeration :
    ((rooted 5).all fun s => atlasKeys.contains (key s)) ∧
    (atlasKeys.all fun c => ((rooted 5).map key).contains c) ∧
    atlasTargets.length = 35 ∧ atlasKeys.Nodup := by native_decide

/-- Each rooted six-cell animal appears among the atlas's explicit D4 representatives. -/
theorem rooted_animal_atlas {A} (h : RootedAnimal 5 A) :
    ∃ (s q : Shape) (g g' : Cell → Cell),
      s.toFinset = A ∧ q ∈ atlasTargets ∧ g ∈ transforms ∧ g' ∈ transforms ∧
      normalize (s.map g) = normalize (q.map g') := by
  obtain ⟨s, hs, hsA⟩ := rooted_complete h
  have hk := (List.all_eq_true.mp atlas_matches_enumeration.1 s hs)
  obtain ⟨q, hq, heq⟩ := List.mem_map.mp (List.contains_iff_mem.mp hk)
  obtain ⟨g, hg, e⟩ := normalization_provenance s
  obtain ⟨g', hg', e'⟩ := normalization_provenance q
  exact ⟨s, q, g, g', hsA, hq, hg, hg', e.trans (heq.symm.trans e'.symm)⟩

theorem connected_hexomino_atlas {A : Finset Cell} (hcard : A.card = 6)
    (hconn : Assembly.ConnectedTo A (fun a b => b ∈ neighbors a) (0,0)) :
    ∃ (s q : Shape) (g g' : Cell → Cell),
      s.toFinset = A ∧ q ∈ atlasTargets ∧ g ∈ transforms ∧ g' ∈ transforms ∧
      normalize (s.map g) = normalize (q.map g') := by
  obtain ⟨n, hn⟩ := rooted_of_connected hconn
  have hc := hn.card
  have he : n = 5 := by omega
  subst n
  exact rooted_animal_atlas hn

def translateOrigin (o p : Cell) : Cell := (p.1-o.1, p.2-o.2)

theorem translateOrigin_injective (o : Cell) : Function.Injective (translateOrigin o) := by
  intro p q h
  apply Prod.ext
  · have hh := congrArg Prod.fst h
    dsimp [translateOrigin] at hh
    omega
  · have hh := congrArg Prod.snd h
    dsimp [translateOrigin] at hh
    omega

theorem translate_adj (o : Cell) {p q : Cell} (h : q ∈ neighbors p) :
    translateOrigin o q ∈ neighbors (translateOrigin o p) := by
  simp only [neighbors, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  rcases h with rfl | rfl | rfl | rfl
  · left
    apply Prod.ext
    · dsimp [translateOrigin]
      omega
    · rfl
  · right; left
    apply Prod.ext
    · dsimp [translateOrigin]
      omega
    · rfl
  · right; right; left
    apply Prod.ext
    · rfl
    · dsimp [translateOrigin]
      omega
  · right; right; right
    apply Prod.ext
    · rfl
    · dsimp [translateOrigin]
      omega

/-- Catalogue coverage for a connected six-cell grid set rooted anywhere. The
normalization identity exhibits the two D4 images and translations explicitly. -/
theorem free_hexomino_atlas {A : Finset Cell} {o : Cell} (hc : A.card = 6)
    (hconn : Assembly.ConnectedTo A (fun a b => b ∈ neighbors a) o) :
    ∃ (s q : Shape) (g g' : Cell → Cell),
      s.toFinset = A.image (translateOrigin o) ∧ q ∈ atlasTargets ∧
      g ∈ transforms ∧ g' ∈ transforms ∧ normalize (s.map g) = normalize (q.map g') := by
  let B := A.image (translateOrigin o)
  have hB : B.card = 6 := (Finset.card_image_of_injective _ (translateOrigin_injective _)).trans hc
  have ho : translateOrigin o o = (0,0) := by simp [translateOrigin]
  have hmap : ∀ {p q}, Assembly.Within A (fun a b => b ∈ neighbors a) p q →
      Assembly.Within B (fun a b => b ∈ neighbors a) (translateOrigin o p) (translateOrigin o q) :=
    fun h => ⟨Finset.mem_image_of_mem _ h.1, Finset.mem_image_of_mem _ h.2.1, translate_adj _ h.2.2⟩
  apply connected_hexomino_atlas hB
  refine ⟨ho ▸ Finset.mem_image_of_mem _ hconn.1, ?_⟩
  intro b hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
  have hpath := hconn.2 a ha
  have e := Relation.ReflTransGen.lift (translateOrigin o) (fun _ _ e => hmap e) hpath
  rwa [ho] at e

#print axioms rooted_complete
#print axioms normalization_provenance
#print axioms counts_through_six
#print axioms free_hexomino_atlas

end F17.ShapeCoverage
