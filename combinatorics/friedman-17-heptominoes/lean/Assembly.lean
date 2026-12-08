import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Disjoint
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Union
import Mathlib.Logic.Relation

/-!
# The connected-assembly reduction for Friedman #17

The statements here are finite-graph theorems. They do not invoke a native
polyomino search or certify the numerical search output. In the application
the vertices are frame cells, and the objects are the specified disjoint
copies of a piece together with the additional cells taken as singletons.
The quotient objects can be added one by one adjacent to what has already
been added. Conversely, adjacent insertion preserves connectivity in the
object graph. All notions are relative to the displayed finite sets.
-/

namespace F17.Assembly

open Relation

universe u v

variable {α : Type u} {ι : Type v}

/-- The restriction of a directed adjacency relation to a finite vertex set. -/
def Within (V : Finset α) (adj : α → α → Prop) (x y : α) : Prop :=
  x ∈ V ∧ y ∈ V ∧ adj x y

/-- Every vertex of `V` can be reached from its distinguished root inside `V`.
For an undirected adjacency relation this is ordinary connectedness. -/
def ConnectedTo (V : Finset α) (adj : α → α → Prop) (root : α) : Prop :=
  root ∈ V ∧ ∀ x ∈ V, ReflTransGen (Within V adj) root x

/-- One legitimate extension: add one fresh vertex that touches the current set. -/
def AdjacentInsert [DecidableEq α] (V : Finset α) (adj : α → α → Prop)
    (S T : Finset α) : Prop :=
  ∃ x ∈ V, x ∉ S ∧ ∃ y ∈ S, adj y x ∧ T = insert x S

theorem connectedTo_singleton [DecidableEq α] (adj : α → α → Prop) (root : α) :
    ConnectedTo {root} adj root := by
  refine ⟨by simp, ?_⟩
  intro x hx
  have he : x = root := Finset.mem_singleton.mp hx
  subst x
  exact ReflTransGen.refl

theorem connectedTo_insert [DecidableEq α] {adj : α → α → Prop}
    {S : Finset α} {root x y : α} (hS : ConnectedTo S adj root)
    (hy : y ∈ S) (hxy : adj y x) :
    ConnectedTo (insert x S) adj root := by
  have lift : ∀ {a b : α}, ReflTransGen (Within S adj) a b →
      ReflTransGen (Within (insert x S) adj) a b := by
    intro a b hab
    exact ReflTransGen.mono (fun _ _ h =>
      ⟨Finset.mem_insert_of_mem h.1, Finset.mem_insert_of_mem h.2.1, h.2.2⟩) hab
  refine ⟨Finset.mem_insert_of_mem hS.1, ?_⟩
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl | hzS
  · exact (lift (hS.2 y hy)).tail
      ⟨Finset.mem_insert_of_mem hy, by simp, hxy⟩
  · exact lift (hS.2 z hzS)

/-- Every finite path which leaves `S` has a first edge crossing from `S`.
This statement does not require symmetric adjacency. -/
theorem crossing_of_path {V S : Finset α} {adj : α → α → Prop}
    {root x : α} (hr : root ∈ S) (hx : x ∉ S)
    (hpath : ReflTransGen (Within V adj) root x) :
    ∃ a ∈ S, ∃ b ∈ V, b ∉ S ∧ adj a b := by
  induction hpath with
  | refl => exact (hx hr).elim
  | @tail b c hp he ih =>
      by_cases hb : b ∈ S
      · exact ⟨b, hb, c, he.2.1, hx, he.2.2⟩
      · exact ih hb

/-- A connected finite set is reached by insertion of one adjacent element
at a time from any subset containing its root. Strict growth of the subset
gives termination. -/
theorem reachable_insert_of_connected [DecidableEq α]
    {V S : Finset α} {adj : α → α → Prop} {root : α}
    (hc : ConnectedTo V adj root) (hS : S ⊆ V) (hr : root ∈ S) :
    ReflTransGen (AdjacentInsert V adj) S V := by
  suffices h : ∀ k : ℕ, ∀ T : Finset α, T ⊆ V → root ∈ T →
      (V \ T).card = k → ReflTransGen (AdjacentInsert V adj) T V by
    exact h _ S hS hr rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro T hTV hrT hk
      by_cases h : T = V
      · subst T
        exact ReflTransGen.refl
      have hmissing : ∃ x ∈ V, x ∉ T := by
        by_contra hn
        apply h
        apply Finset.Subset.antisymm hTV
        intro x hx
        by_contra hxt
        exact hn ⟨x, hx, hxt⟩
      obtain ⟨v, hv, hvT⟩ := hmissing
      obtain ⟨y, hyT, x, hxV, hxT, hxy⟩ := crossing_of_path hrT hvT (hc.2 v hv)
      have hnextV : insert x T ⊆ V := Finset.insert_subset hxV hTV
      have hdiff : V \ insert x T ⊂ V \ T := by
        apply Finset.ssubset_iff_subset_ne.mpr
        constructor
        · intro z hz
          obtain ⟨hzV, hzT⟩ := Finset.mem_sdiff.mp hz
          exact Finset.mem_sdiff.mpr ⟨hzV, fun h => hzT (Finset.mem_insert_of_mem h)⟩
        · intro hEq
          have hOld : x ∈ V \ T := Finset.mem_sdiff.mpr ⟨hxV, hxT⟩
          have hNew : x ∈ V \ insert x T := by rwa [hEq]
          exact (Finset.mem_sdiff.mp hNew).2 (Finset.mem_insert_self x T)
      have hlt : (V \ insert x T).card < k := by
        rw [← hk]
        exact Finset.card_lt_card hdiff
      have hstep : AdjacentInsert V adj T (insert x T) := ⟨x, hxV, hxT, y, hyT, hxy, rfl⟩
      exact (ReflTransGen.single hstep).trans
        (ih _ hlt _ hnextV (Finset.mem_insert_of_mem hrT) rfl)

theorem adjacent_insert_preserves_connected [DecidableEq α]
    {V S T : Finset α} {adj : α → α → Prop} {root : α}
    (h : ReflTransGen (AdjacentInsert V adj) S T) (hc : ConnectedTo S adj root) :
    ConnectedTo T adj root := by
  induction h with
  | refl => exact hc
  | tail _ hstep ih =>
      obtain ⟨x, _, _, y, hy, hxy, rfl⟩ := hstep
      exact connectedTo_insert ih hy hxy

/-- Connectedness of a rooted finite set is precisely the permissibility
of assembling it by adjacent singleton insertion from its root. -/
theorem connectedTo_iff_adjacent_insertion [DecidableEq α]
    {V : Finset α} {adj : α → α → Prop} {root : α} :
    ConnectedTo V adj root ↔ ReflTransGen (AdjacentInsert V adj) {root} V := by
  constructor
  · intro hc
    exact reachable_insert_of_connected hc (by simpa using hc.1) (by simp)
  · intro h
    exact adjacent_insert_preserves_connected h (connectedTo_singleton adj root)

/-- An edge in the quotient/contact graph of labelled objects. Objects are
distinct, and at least one cell in the first touches a cell in the second. -/
def ObjectAdjacent (cells : ι → Finset α) (adj : α → α → Prop) (i j : ι) : Prop :=
  i ≠ j ∧ ∃ x ∈ cells i, ∃ y ∈ cells j, adj x y

private theorem map_walk_of_edge_or_eq {adj : α → α → Prop} {edge : ι → ι → Prop}
    (f : α → ι) (hf : ∀ {x y}, adj x y → f x = f y ∨ edge (f x) (f y))
    {a b : α} (h : ReflTransGen adj a b) :
    ReflTransGen edge (f a) (f b) := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ he ih =>
      rcases hf he with hh | hh
      · rwa [← hh]
      · exact ih.tail hh

/-- The contact graph of a finite partition of a connected cell set is
connected. No hypothesis of internal connectivity is needed for this
direction: a given cell path projects to an object walk, with repeats
deleted. The cover hypotheses are all relative to the actual frame cells. -/
theorem quotient_connected {V : Finset α} {I : Finset ι} {adj : α → α → Prop}
    {cells : ι → Finset α} {rootCell : α} {rootObject : ι}
    (hconn : ConnectedTo V adj rootCell)
    (hcover : ∀ x ∈ V, ∃ i ∈ I, x ∈ cells i)
    (hunique : ∀ {x : α} {i j : ι}, i ∈ I → j ∈ I →
      x ∈ cells i → x ∈ cells j → i = j)
    (hnonempty : ∀ i ∈ I, ∃ x ∈ V, x ∈ cells i)
    (hrI : rootObject ∈ I) (hrC : rootCell ∈ cells rootObject) :
    ConnectedTo I (ObjectAdjacent cells adj) rootObject := by
  classical
  let owner (x : α) : ι := if h : x ∈ V then Classical.choose (hcover x h) else rootObject
  have owner_spec {x : α} (hx : x ∈ V) : owner x ∈ I ∧ x ∈ cells (owner x) := by
    simp only [owner, dif_pos hx]
    exact Classical.choose_spec (hcover x hx)
  have owner_eq {x : α} {i : ι} (hx : x ∈ V) (hi : i ∈ I) (hxI : x ∈ cells i) :
      owner x = i := hunique (owner_spec hx).1 hi (owner_spec hx).2 hxI
  have step {x y : α} (h : Within V adj x y) :
      owner x = owner y ∨ Within I (ObjectAdjacent cells adj) (owner x) (owner y) := by
    rcases eq_or_ne (owner x) (owner y) with heq | hne
    · exact Or.inl heq
    · have hx := owner_spec h.1
      have hy := owner_spec h.2.1
      exact Or.inr ⟨hx.1, hy.1, hne, x, hx.2, y, hy.2, h.2.2⟩
  refine ⟨hrI, ?_⟩
  intro i hi
  obtain ⟨x, hxV, hxI⟩ := hnonempty i hi
  have hp := map_walk_of_edge_or_eq owner (fun h => step h) (hconn.2 x hxV)
  rwa [owner_eq hconn.1 hrI hrC, owner_eq hxV hi hxI] at hp

/-- The abstract completeness theorem used for connected-frame generation:
if labelled disjoint packing pieces and extra singleton cells cover a
connected frame, any chosen root object reaches the whole object set by
adjoining touching objects one at a time. This holds with any number of
objects or extras and regardless of piece shape. -/
theorem frame_assembly_complete [DecidableEq ι]
    {V : Finset α} {I : Finset ι} {adj : α → α → Prop}
    {cells : ι → Finset α} {rootCell : α} {rootObject : ι}
    (hconn : ConnectedTo V adj rootCell)
    (hcover : ∀ x ∈ V, ∃ i ∈ I, x ∈ cells i)
    (hunique : ∀ {x : α} {i j : ι}, i ∈ I → j ∈ I →
      x ∈ cells i → x ∈ cells j → i = j)
    (hnonempty : ∀ i ∈ I, ∃ x ∈ V, x ∈ cells i)
    (hrI : rootObject ∈ I) (hrC : rootCell ∈ cells rootObject) :
    ReflTransGen (AdjacentInsert I (ObjectAdjacent cells adj)) {rootObject} I :=
  connectedTo_iff_adjacent_insertion.mp
    (quotient_connected hconn hcover hunique hnonempty hrI hrC)

/-- A walk valid in `S` remains valid in a larger vertex set. -/
theorem walk_of_subset {S T : Finset α} {adj : α → α → Prop} {x y : α}
    (hST : S ⊆ T) (h : ReflTransGen (Within S adj) x y) :
    ReflTransGen (Within T adj) x y :=
  ReflTransGen.mono (fun _ _ he => ⟨hST he.1, hST he.2.1, he.2.2⟩) h

/-- In an undirected cell graph, adjoining a connected set touching a
connected set preserves connectedness of their union. -/
theorem connected_union_of_touch [DecidableEq α]
    {A B : Finset α} {adj : α → α → Prop} {rootA rootB a b : α}
    (hsymm : Symmetric adj)
    (hA : ConnectedTo A adj rootA) (hB : ConnectedTo B adj rootB)
    (ha : a ∈ A) (hb : b ∈ B) (hab : adj a b) :
    ConnectedTo (A ∪ B) adj rootA := by
  have hSA : A ⊆ A ∪ B := fun _ hx => Finset.mem_union.mpr (Or.inl hx)
  have hSB : B ⊆ A ∪ B := fun _ hx => Finset.mem_union.mpr (Or.inr hx)
  have hBSymm : Symmetric (Within B adj) := fun _ _ he =>
    ⟨he.2.1, he.1, hsymm he.2.2⟩
  have hbPath : ReflTransGen (Within B adj) b rootB :=
    ReflTransGen.symmetric hBSymm (hB.2 b hb)
  refine ⟨hSA hA.1, ?_⟩
  intro z hz
  rcases Finset.mem_union.mp hz with hzA | hzB
  · exact walk_of_subset hSA (hA.2 z hzA)
  · have h₁ : ReflTransGen (Within (A ∪ B) adj) rootA b :=
      (walk_of_subset hSA (hA.2 a ha)).tail ⟨hSA ha, hSB hb, hab⟩
    exact h₁.trans (walk_of_subset hSB (hbPath.trans (hB.2 z hzB)))

/-- For internally connected objects in an undirected cell graph, every
sequence of touching-object insertions preserves connectedness of the
actual assembled cells, not only of the contact graph. -/
theorem assembled_cells_connected [DecidableEq α] [DecidableEq ι]
    {I S T : Finset ι} {adj : α → α → Prop} {cells : ι → Finset α} {root : α}
    (hsymm : Symmetric adj)
    (hpieces : ∀ i ∈ I, ∃ x, ConnectedTo (cells i) adj x)
    (h : ReflTransGen (AdjacentInsert I (ObjectAdjacent cells adj)) S T)
    (hc : ConnectedTo (S.biUnion cells) adj root) :
    ConnectedTo (T.biUnion cells) adj root := by
  induction h with
  | refl => exact hc
  | tail _ hstep ih =>
      obtain ⟨i, hi, _, j, hj, hjAdj, rfl⟩ := hstep
      obtain ⟨_, a, ha, b, hb, hab⟩ := hjAdj
      obtain ⟨x, hx⟩ := hpieces i hi
      have ha' : a ∈ _ := Finset.mem_biUnion.mpr ⟨j, hj, ha⟩
      rw [Finset.biUnion_insert, Finset.union_comm]
      exact connected_union_of_touch hsymm ih hx ha' hb hab

/-- Explicit partition interface: the exact cover is a finite union
of the objects, each nonempty and pairwise disjoint. -/
theorem frame_assembly_complete_of_partition [DecidableEq α] [DecidableEq ι]
    {V : Finset α} {I : Finset ι} {adj : α → α → Prop}
    {cells : ι → Finset α} {rootCell : α} {rootObject : ι}
    (hconn : ConnectedTo V adj rootCell) (hV : V = I.biUnion cells)
    (hdisj : ∀ {i j : ι}, i ∈ I → j ∈ I → i ≠ j → Disjoint (cells i) (cells j))
    (hne : ∀ i ∈ I, (cells i).Nonempty)
    (hrI : rootObject ∈ I) (hrC : rootCell ∈ cells rootObject) :
    ReflTransGen (AdjacentInsert I (ObjectAdjacent cells adj)) {rootObject} I := by
  apply frame_assembly_complete hconn _ _ _ hrI hrC
  · intro x hx
    rw [hV] at hx
    exact Finset.mem_biUnion.mp hx
  · intro x i j hi hj hxi hxj
    by_contra hneq
    exact Finset.disjoint_left.mp (hdisj hi hj hneq) hxi hxj
  · intro i hi
    obtain ⟨x, hx⟩ := hne i hi
    refine ⟨x, ?_, hx⟩
    rw [hV]
    exact Finset.mem_biUnion.mpr ⟨i, hi, hx⟩

/-- The adjacency rule really inserts one new object at each step. -/
theorem adjacentInsert_card [DecidableEq α] {V S T : Finset α}
    {adj : α → α → Prop} (h : AdjacentInsert V adj S T) :
    T.card = S.card + 1 := by
  obtain ⟨x, _, hx, _, _, _, rfl⟩ := h
  exact Finset.card_insert_of_not_mem hx

end F17.Assembly
