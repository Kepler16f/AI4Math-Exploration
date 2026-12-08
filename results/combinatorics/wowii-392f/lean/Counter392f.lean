import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! An exact finite counterexample to Written on the Wall II #392f. -/
namespace Wow392f

inductive Vertex where
  | block (i : Fin 3) (v : Fin 9)
  | support (i : Fin 2)
  | leaf (i : Fin 2)
  deriving DecidableEq, Fintype

open Vertex
open SimpleGraph

abbrev V := Vertex

def blockEdges : List (ℕ × ℕ) :=
  [(1,2),(1,3),(0,4),(0,5),(2,4),(2,5),(3,4),(3,5),(0,6),(6,7),(7,8),(8,1)]

def blockAdj (v w : Fin 9) : Prop :=
  (v.val,w.val) ∈ blockEdges ∨ (w.val,v.val) ∈ blockEdges

instance : DecidableRel blockAdj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

def adj : V → V → Prop
  | block i v, block j w => i = j ∧ blockAdj v w
  | block _ v, Vertex.support _ | Vertex.support _, block _ v => v = 7
  | Vertex.support i, leaf j | leaf j, Vertex.support i => i = j
  | _, _ => False

instance : DecidableRel adj := by
  intro v w
  cases v <;> cases w <;> unfold adj <;> infer_instance

private theorem blockNoLoop (v : Fin 9) : ¬blockAdj v v := by
  fin_cases v <;> decide

def counterGraph : SimpleGraph V where
  Adj := adj
  symm := by
    intro v w h
    cases v <;> cases w <;> simp only [adj] at *
    all_goals try first | contradiction | assumption | exact h.symm
    exact ⟨h.1.symm, h.2.symm⟩
  loopless := by
    intro v h
    cases v
    · exact blockNoLoop _ h.2
    · exact h
    · exact h

instance : DecidableRel counterGraph.Adj := inferInstanceAs (DecidableRel adj)

def twoDominates (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ v, v ∉ D → ∃ a ∈ D, ∃ b ∈ D, a ≠ b ∧ G.Adj v a ∧ G.Adj v b

def blockFeasible (D : Finset (Fin 9)) : Prop :=
  ∀ v : Fin 9, v ≠ 7 → v ∉ D →
    2 ≤ (D.filter (fun w => blockAdj v w)).card

instance (D) : Decidable (blockFeasible D) := by
  unfold blockFeasible
  infer_instance

private def validList (L : List (Fin 9)) : Bool :=
  (List.finRange 9).all (fun v =>
    v == 7 || L.contains v || decide (2 ≤ (L.filter (fun w => decide (blockAdj v w))).length))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedBlock :
    (List.finRange 9).sublists.all (fun L => !validList L || decide (5 ≤ L.length)) = true := by
  decide

theorem block_bound (D : Finset (Fin 9)) (h : blockFeasible D) : 5 ≤ D.card := by
  let L := (List.finRange 9).filter (fun v => decide (v ∈ D))
  have hL (v : Fin 9) : v ∈ L ↔ v ∈ D := by simp [L, List.mem_finRange]
  have hsub : List.Sublist L (List.finRange 9) := List.filter_sublist
  have hnd := (List.nodup_finRange 9).sublist hsub
  have hto : L.toFinset = D := by ext v; simpa using hL v
  have hcard : L.length = D.card := by rw [← List.toFinset_card_of_nodup hnd, hto]
  have hvalid : validList L = true := by
    apply List.all_eq_true.mpr
    intro v hv
    by_cases hv7 : v = 7
    · simp [hv7]
    by_cases hvD : v ∈ D
    · simp [hv7, List.contains_iff_mem, (hL _).mpr hvD]
    · let T := L.filter (fun w => decide (blockAdj v w))
      have ht : T.toFinset = D.filter (blockAdj v) := by
        ext w
        simp [T,hL]
      have hc : T.length = (D.filter (blockAdj v)).card := by
        rw [← List.toFinset_card_of_nodup (hnd.sublist List.filter_sublist), ht]
      have hlen : 2 ≤ T.length := hc.symm ▸ h v hv7 hvD
      simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem, decide_eq_true_eq]
      exact Or.inr hlen
  have hw := (List.all_eq_true.mp checkedBlock) L (List.mem_sublists.mpr hsub)
  simpa [hvalid, hcard] using hw

def bin (i : Fin 3) (D : Finset V) : Finset (Fin 9) :=
  Finset.univ.filter (fun v => block i v ∈ D)

def blockEmbed (i : Fin 3) : Fin 9 ↪ V :=
  ⟨block i, by intro v w h; cases h; rfl⟩

def leafEmbed : Fin 2 ↪ V :=
  ⟨leaf, by intro v w h; cases h; rfl⟩

private theorem mem_bin (i : Fin 3) (D : Finset V) (v : Fin 9) :
    v ∈ bin i D ↔ block i v ∈ D := by simp [bin]

private theorem in_block_of_adj {i : Fin 3} {v : Fin 9} (hv : v ≠ 7)
    {w : V} (h : counterGraph.Adj (block i v) w) :
    ∃ x : Fin 9, w = block i x ∧ blockAdj v x := by
  cases w with
  | block j x =>
    change i = j ∧ blockAdj v x at h
    exact ⟨x, by rw [h.1], h.2⟩
  | support j => exact (hv h).elim
  | leaf j => exact h.elim

private theorem bin_feasible {D : Finset V} (h : twoDominates counterGraph D) (i : Fin 3) :
    blockFeasible (bin i D) := by
  intro v hv hvD
  obtain ⟨a, ha, b, hb, hab, ha', hb'⟩ :=
    h (block i v) (fun hD => hvD ((mem_bin i D v).mpr hD))
  obtain ⟨x, rfl, hx⟩ := in_block_of_adj hv ha'
  obtain ⟨y, rfl, hy⟩ := in_block_of_adj hv hb'
  have hxy : x ≠ y := fun e => hab (congrArg (block i) e)
  have hsub : ({x,y} : Finset (Fin 9)) ⊆ (bin i D).filter (blockAdj v) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨(mem_bin i D _).mpr ha, hx⟩
    · exact Finset.mem_filter.mpr ⟨(mem_bin i D _).mpr hb, hy⟩
  simpa [hxy] using Finset.card_le_card hsub

private theorem leaf_in {D : Finset V} (h : twoDominates counterGraph D) (i : Fin 2) :
    leaf i ∈ D := by
  by_contra hn
  obtain ⟨a, _, b, _, hab, ha, hb⟩ := h (leaf i) hn
  have unique (v : V) (hv : counterGraph.Adj (leaf i) v) : v = Vertex.support i := by
    cases v <;> try exact hv.elim
    exact congrArg Vertex.support hv
  exact hab ((unique a ha).trans (unique b hb).symm)

theorem domination_lower (D : Finset V) (h : twoDominates counterGraph D) : 17 ≤ D.card := by
  let X : Fin 3 → Finset V := fun i => (bin i D).map (blockEmbed i)
  let P : Finset V := Finset.univ.map leafEmbed
  have hc (i : Fin 3) : 5 ≤ (X i).card := by
    simp only [X, Finset.card_map]
    exact block_bound _ (bin_feasible h i)
  have hp : P.card = 2 := by simp [P]
  have hs (i : Fin 3) : X i ⊆ D := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
    exact (mem_bin i D v).mp hv
  have hsP : P ⊆ D := by
    intro x hx
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hx
    exact leaf_in h v
  have hd (i j : Fin 3) (hne : i ≠ j) : Disjoint (X i) (X j) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨v, _, e⟩ := Finset.mem_map.mp hx
    obtain ⟨w, _, f⟩ := Finset.mem_map.mp hy
    have he : block i v = block j w := e.trans f.symm
    injection he with h1 _
    exact hne h1
  have hdP (i : Fin 3) : Disjoint (X i) P := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨v, _, e⟩ := Finset.mem_map.mp hx
    obtain ⟨w, _, f⟩ := Finset.mem_map.mp hy
    have he : block i v = leaf w := e.trans f.symm
    cases he
  have hj : Disjoint ((X 0 ∪ X 1) ∪ X 2) P :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨hdP 0, hdP 1⟩, hdP 2⟩
  have hk : Disjoint (X 0 ∪ X 1) (X 2) :=
    Finset.disjoint_union_left.mpr ⟨hd 0 2 (by decide), hd 1 2 (by decide)⟩
  have hu : (((X 0 ∪ X 1) ∪ X 2) ∪ P) ⊆ D :=
    Finset.union_subset (Finset.union_subset (Finset.union_subset (hs 0) (hs 1)) (hs 2)) hsP
  have hcard := Finset.card_le_card hu
  rw [Finset.card_union_of_disjoint hj, Finset.card_union_of_disjoint hk,
    Finset.card_union_of_disjoint (hd 0 1 (by decide)), hp] at hcard
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  omega

def domPred : V → Prop
  | block _ j => j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 7
  | Vertex.support _ => False
  | leaf _ => True

instance : DecidablePred domPred := by
  intro v
  cases v <;> unfold domPred <;> infer_instance

def domWitness : Finset V := Finset.univ.filter domPred

theorem domWitness_card : domWitness.card = 17 := by decide

private def witnessCheck (v : V) : Bool :=
  decide (v ∈ domWitness ∨ 2 ≤ (domWitness.filter (counterGraph.Adj v)).card)

theorem domination_upper : twoDominates counterGraph domWitness := by
  have checked : ∀ v, witnessCheck v = true := by decide
  intro v hv
  have hh : v ∈ domWitness ∨ 2 ≤ (domWitness.filter (counterGraph.Adj v)).card :=
    of_decide_eq_true (checked v)
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (hh.resolve_left hv)
  obtain ⟨haD, ha'⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbD, hb'⟩ := Finset.mem_filter.mp hb
  exact ⟨a, haD, b, hbD, hab, ha', hb'⟩


private theorem subMatchVertsCard {M : counterGraph.Subgraph} (hM : M.IsMatching) :
    M.verts.ncard = 2 * M.edgeSet.ncard := by
  classical
  letI : Fintype M.verts := Fintype.ofFinite _
  letI : Fintype M.coe.edgeSet := Fintype.ofFinite _
  have hii : (M.coe.edgeSet).ncard = M.edgeSet.ncard := by
    rw [← M.image_coe_edgeSet_coe]
    symm
    exact Set.ncard_image_of_injOn ((Sym2.map.injective Subtype.val_injective).injOn)
  have hh : ∀ v : M.verts, M.degree v = 1 := fun v =>
    (SimpleGraph.Subgraph.degree_eq_one_iff_unique_adj).2 (hM v.property)
  have hs := M.coe.sum_degrees_eq_twice_card_edges
  simp only [SimpleGraph.Subgraph.coe_degree, hh, Finset.sum_const,
    nsmul_eq_mul, mul_one, Finset.card_univ] at hs
  rw [← hii]
  simpa [Set.ncard_eq_toFinset_card', Set.toFinset_card, SimpleGraph.edgeFinset_card] using hs

private def selectEdges (M : counterGraph.Subgraph) (p : V → V → Prop)
    (hp : Symmetric p) : counterGraph.Subgraph where
  verts := {v | ∃ w, M.Adj v w ∧ p v w}
  Adj := fun v w => M.Adj v w ∧ p v w
  adj_sub := fun h => M.adj_sub h.1
  edge_vert := fun h => ⟨_, h⟩
  symm := fun _ _ h => ⟨M.symm h.1, hp h.2⟩

private theorem selectEdges_matching {M : counterGraph.Subgraph}
    (hm : M.IsMatching) (p : V → V → Prop) (hp : Symmetric p) :
    (selectEdges M p hp).IsMatching := by
  rintro v ⟨w, hw, hpw⟩
  exact ⟨w, ⟨hw, hpw⟩, fun _ h => hm.eq_of_adj_left h.1 hw⟩

private def onBlock (i : Fin 3) : Set V := Set.range (block i)
private def atSupport : Set V := Set.range Vertex.support

private def blockM (M : counterGraph.Subgraph) (i : Fin 3) : counterGraph.Subgraph :=
  selectEdges M (fun v w => v ∈ onBlock i ∧ w ∈ onBlock i) (fun _ _ h => h.symm)

private def supportM (M : counterGraph.Subgraph) : counterGraph.Subgraph :=
  selectEdges M (fun v w => v ∈ atSupport ∨ w ∈ atSupport) (fun _ _ h => h.symm)

private theorem ncardRangeLE {ι : Type*} [Fintype ι] (f : ι → V) :
    (Set.range f).ncard ≤ Fintype.card ι := by
  have h := Set.ncard_image_le (f := f) (s := Set.univ) (Set.toFinite _)
  simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using h

private theorem blockM_bound (M : counterGraph.Subgraph) (hm : M.IsMatching) (i : Fin 3) :
    (blockM M i).edgeSet.ncard ≤ 4 := by
  have hc := subMatchVertsCard (selectEdges_matching hm
      (fun v w => v ∈ onBlock i ∧ w ∈ onBlock i) (fun _ _ h => h.symm))
  change (blockM M i).verts.ncard = 2 * (blockM M i).edgeSet.ncard at hc
  have hsub : (blockM M i).verts ⊆ onBlock i := by rintro _ ⟨_, _, h, _⟩; exact h
  have hb := Set.ncard_le_ncard hsub
  have h9 : (onBlock i).ncard ≤ 9 := by
    unfold onBlock
    simpa using ncardRangeLE (block i)
  omega

private theorem supportM_bound (M : counterGraph.Subgraph) (hm : M.IsMatching) :
    (supportM M).edgeSet.ncard ≤ 2 := by
  classical
  let other (i : Fin 2) : V :=
    if h : ∃ w, M.Adj (Vertex.support i) w then Classical.choose h else Vertex.support i
  have hother (i : Fin 2) (w : V) (h : M.Adj (Vertex.support i) w) : other i = w := by
    dsimp [other]
    rw [dif_pos ⟨w,h⟩]
    exact hm.eq_of_adj_left (Classical.choose_spec (⟨w,h⟩ : ∃ x, M.Adj (Vertex.support i) x)) h
  have hsub : (supportM M).verts ⊆ atSupport ∪ Set.range other := by
    rintro v ⟨w, he, hv | ⟨i, rfl⟩⟩
    · exact Or.inl hv
    · exact Or.inr ⟨i, hother i v (M.symm he)⟩
  have hS : atSupport.ncard ≤ 2 := by unfold atSupport; simpa using ncardRangeLE Vertex.support
  have hO : (Set.range other).ncard ≤ 2 := by simpa using ncardRangeLE other
  have hc := subMatchVertsCard (selectEdges_matching hm
      (fun v w => v ∈ atSupport ∨ w ∈ atSupport) (fun _ _ h => h.symm))
  change (supportM M).verts.ncard = 2 * (supportM M).edgeSet.ncard at hc
  have ha := Set.ncard_le_ncard hsub
  have hb := Set.ncard_union_le atSupport (Set.range other)
  omega

private theorem blocksOrSupport {v w : V} (h : counterGraph.Adj v w) :
    (v ∈ atSupport ∨ w ∈ atSupport) ∨ ∃ i, v ∈ onBlock i ∧ w ∈ onBlock i := by
  cases v with
  | block i x =>
    cases w with
    | block j y =>
      have e : i = j := h.1
      subst j
      exact Or.inr ⟨i, ⟨x,rfl⟩, ⟨y,rfl⟩⟩
    | support j => exact Or.inl (Or.inr ⟨j,rfl⟩)
    | leaf j => exact h.elim
  | support i => exact Or.inl (Or.inl ⟨i,rfl⟩)
  | leaf i =>
    cases w with
    | block j x => exact h.elim
    | support j => exact Or.inl (Or.inr ⟨j,rfl⟩)
    | leaf j => exact h.elim

theorem matching_upper (M : counterGraph.Subgraph) (hm : M.IsMatching) :
    M.edgeSet.ncard ≤ 14 := by
  let A := (supportM M).edgeSet
  let B (i : Fin 3) := (blockM M i).edgeSet
  have hs : M.edgeSet ⊆ ((A ∪ B 0) ∪ B 1) ∪ B 2 := by
    rintro ⟨v,w⟩ he
    have h : M.Adj v w := he
    rcases blocksOrSupport (M.adj_sub h) with hh | ⟨i, hi, hj⟩
    · exact Or.inl (Or.inl (Or.inl (show s(v,w) ∈ A from ⟨h,hh⟩)))
    · have hw : s(v,w) ∈ B i := ⟨h,hi,hj⟩
      fin_cases i
      · exact Or.inl (Or.inl (Or.inr hw))
      · exact Or.inl (Or.inr hw)
      · exact Or.inr hw
  have ha : A.ncard ≤ 2 := supportM_bound _ hm
  have hb0 : (B 0).ncard ≤ 4 := blockM_bound _ hm 0
  have hb1 : (B 1).ncard ≤ 4 := blockM_bound _ hm 1
  have hb2 : (B 2).ncard ≤ 4 := blockM_bound _ hm 2
  have hM := Set.ncard_le_ncard hs
  have h0 := Set.ncard_union_le A (B 0)
  have h1 := Set.ncard_union_le (A ∪ B 0) (B 1)
  have h2 := Set.ncard_union_le ((A ∪ B 0) ∪ B 1) (B 2)
  omega

def partner : V → Option V
  | block i v =>
    if v = 0 then some (block i 6) else if v = 6 then some (block i 0)
    else if v = 7 then some (block i 8) else if v = 8 then some (block i 7)
    else if v = 1 then some (block i 2) else if v = 2 then some (block i 1)
    else if v = 3 then some (block i 4) else if v = 4 then some (block i 3)
    else none
  | Vertex.support i => some (leaf i)
  | leaf i => some (Vertex.support i)

private theorem partnerSymm : ∀ v w, partner v = some w → partner w = some v := by decide
private theorem partnerAdj : ∀ v w, partner v = some w → counterGraph.Adj v w := by decide

def matchWitness : counterGraph.Subgraph where
  verts := {v | (partner v).isSome}
  Adj := fun v w => partner v = some w
  adj_sub := fun {v w} => partnerAdj v w
  edge_vert := by intro v w h; change (partner v).isSome = true; simp [h]
  symm := partnerSymm

theorem matchWitness_matching : matchWitness.IsMatching := by
  intro v hv
  change (partner v).isSome = true at hv
  cases h : partner v with
  | none => simp [h] at hv
  | some w =>
    refine ⟨w, h, ?_⟩
    intro x hx
    change partner v = some x at hx
    exact Option.some.inj (hx.symm.trans h)

theorem matchWitness_card : matchWitness.edgeSet.ncard = 14 := by
  have hc := subMatchVertsCard matchWitness_matching
  let T : Finset V := Finset.univ.filter (fun v => (partner v).isSome)
  have he : matchWitness.verts = (T : Set V) := by
    ext v
    change (partner v).isSome = true ↔ v ∈ T
    simp [T]
  have ht : T.card = 28 := by decide
  rw [he, Set.ncard_coe_Finset, ht] at hc
  omega


private theorem step (i : Fin 3) (u v : Fin 9) (h : blockAdj u v) :
    counterGraph.Reachable (block i u) (block i v) :=
  (show counterGraph.Adj (block i u) (block i v) from ⟨rfl,h⟩).reachable

private theorem hub_reachable (i : Fin 3) (v : Fin 9) :
    counterGraph.Reachable (block i 7) (block i v) := by
  have h6 := step i 7 6 (by decide)
  have h8 := step i 7 8 (by decide)
  have h0 := h6.trans (step i 6 0 (by decide))
  have h1 := h8.trans (step i 8 1 (by decide))
  have h2 := h1.trans (step i 1 2 (by decide))
  have h3 := h1.trans (step i 1 3 (by decide))
  have h4 := h0.trans (step i 0 4 (by decide))
  have h5 := h0.trans (step i 0 5 (by decide))
  fin_cases v
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact SimpleGraph.Reachable.refl _
  · exact h8

theorem connected : counterGraph.Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable counterGraph).mpr
  use Vertex.support (0 : Fin 2)
  have go (i : Fin 3) : counterGraph.Reachable (Vertex.support 0) (block i 7) :=
    (show counterGraph.Adj (Vertex.support 0) (block i 7) from rfl).reachable
  have back (i : Fin 2) : counterGraph.Reachable (Vertex.support 0) (Vertex.support i) :=
    (go 0).trans (show counterGraph.Adj (block 0 7) (Vertex.support i) from rfl).reachable
  intro v
  cases v with
  | block i j => exact (go i).trans (hub_reachable i j)
  | support i => exact back i
  | leaf i =>
    exact (back i).trans (show counterGraph.Adj (Vertex.support i) (leaf i) from rfl).reachable

theorem vertex_count : Fintype.card V = 31 := by decide

def degreeCount (v : V) : ℕ := (Finset.univ.filter (counterGraph.Adj v)).card
theorem degreeCount_eq (v : V) : degreeCount v = counterGraph.degree v := by
  unfold degreeCount SimpleGraph.degree
  rw [SimpleGraph.neighborFinset_eq_filter]

def minVertices : Finset V :=
  Finset.univ.filter (fun v => ∀ w, degreeCount v ≤ degreeCount w)
def degreeTwo : Finset V := Finset.univ.filter (fun v => degreeCount v = 2)

def openNeighbors (F : Finset V) : Finset V :=
  Finset.univ.filter (fun v => ∃ w ∈ F, counterGraph.Adj v w)

def correction : Finset V :=
  Finset.univ.filter (fun v => ((openNeighbors minVertices).filter (counterGraph.Adj v)).card = 1)

theorem minVertices_exact : minVertices = {leaf 0, leaf 1} := by decide

theorem degreeTwo_exact : degreeTwo =
    {block 0 6, block 0 8, block 1 6, block 1 8, block 2 6, block 2 8} := by decide

theorem correction_card : correction.card = 2 := by
  unfold correction
  rw [minVertices_exact]
  decide

private theorem independentB (u v : V)
    (hu : u ∈ openNeighbors degreeTwo) (hv : v ∈ openNeighbors degreeTwo) :
    ¬counterGraph.Adj u v := by
  have checked : ∀ u v, u ∈ openNeighbors degreeTwo → v ∈ openNeighbors degreeTwo →
      ¬counterGraph.Adj u v := by
    rw [degreeTwo_exact]
    decide
  exact checked u v hu hv

def neighborDegreeTwoGraph : SimpleGraph (↑(openNeighbors degreeTwo) : Set V) :=
  counterGraph.induce (↑(openNeighbors degreeTwo) : Set V)

theorem neighborDegreeTwoGraph_empty : neighborDegreeTwoGraph = ⊥ := by
  ext u v
  constructor
  · intro h
    exact (independentB u v u.property v.property h).elim
  · intro h; exact h.elim

noncomputable def gamma2 : ℕ :=
  sInf {n | ∃ D : Finset V, twoDominates counterGraph D ∧ D.card = n}

noncomputable def matchingNumber {α : Type*} (G : SimpleGraph α) : ℕ :=
  sSup {n | ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = n}

theorem gamma2_value : gamma2 = 17 := by
  let T : Set ℕ := {n | ∃ D : Finset V, twoDominates counterGraph D ∧ D.card = n}
  have ht : 17 ∈ T := ⟨domWitness, domination_upper, domWitness_card⟩
  apply le_antisymm (csInf_le (OrderBot.bddBelow T) ht)
  apply le_csInf ⟨17,ht⟩
  rintro n ⟨D,h,rfl⟩
  exact domination_lower D h

theorem global_matching_value : matchingNumber counterGraph = 14 := by
  let T : Set ℕ := {n | ∃ M : counterGraph.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = n}
  have ht : 14 ∈ T := ⟨matchWitness, matchWitness_matching, matchWitness_card⟩
  have hub : ∀ n ∈ T, n ≤ 14 := by
    rintro n ⟨M,h,rfl⟩
    exact matching_upper M h
  exact le_antisymm (csSup_le ⟨14,ht⟩ hub) (le_csSup ⟨14,hub⟩ ht)

private theorem bottom_matching_value (α : Type*) :
    matchingNumber (⊥ : SimpleGraph α) = 0 := by
  apply le_antisymm _ (Nat.zero_le _)
  let G : SimpleGraph α := ⊥
  have hM (M : G.Subgraph) : M.edgeSet = ∅ := by
    ext e
    constructor
    · rintro h
      have no : ∀ e : Sym2 α, e ∉ M.edgeSet := by
        rintro ⟨v,w⟩ h
        exact M.adj_sub h
      exact (no e h).elim
    · simp
  have he : (⊥ : G.Subgraph).IsMatching := by intro v hv; exact hv.elim
  let T : Set ℕ := {n | ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = n}
  have hz : 0 ∈ T := ⟨⊥, he, by rw [hM]; simp⟩
  show sSup T ≤ 0
  apply csSup_le ⟨0,hz⟩
  rintro n ⟨M,_,rfl⟩
  rw [hM]
  simp

theorem local_matching_value : matchingNumber neighborDegreeTwoGraph = 0 := by
  rw [neighborDegreeTwoGraph_empty]
  exact bottom_matching_value _

theorem counterexample392f :
    counterGraph.Connected ∧ 2 < Fintype.card V ∧
    matchingNumber counterGraph + matchingNumber neighborDegreeTwoGraph + correction.card < gamma2 := by
  refine ⟨connected, by rw [vertex_count]; decide, ?_⟩
  rw [global_matching_value, local_matching_value, correction_card, gamma2_value]
  decide

end Wow392f
