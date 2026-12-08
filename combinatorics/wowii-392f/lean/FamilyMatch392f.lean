import FamilyDefs392f

namespace Wow392f.Family
open SimpleGraph Finset
open scoped BigOperators
open Wow392d
private def matchSupports (k : ℕ) : Finset (Vertex k) := {aux 0, aux 1}

private theorem count_verts {V : Type*} [Fintype V] {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsMatching) :
    M.verts.ncard = 2 * M.edgeSet.ncard := by
  classical
  letI : Fintype M.verts := Fintype.ofFinite _
  letI : Fintype M.coe.edgeSet := Fintype.ofFinite _
  have hii : (M.coe.edgeSet).ncard = M.edgeSet.ncard := by
    rw [← M.image_coe_edgeSet_coe]
    symm
    exact Set.ncard_image_of_injOn
      ((Sym2.map.injective Subtype.val_injective).injOn)
  have hh : ∀ v : M.verts, M.degree v = 1 := fun v =>
    (SimpleGraph.Subgraph.degree_eq_one_iff_unique_adj).2 (hM v.property)
  have hs := M.coe.sum_degrees_eq_twice_card_edges
  simp only [SimpleGraph.Subgraph.coe_degree, hh, Finset.sum_const,
    nsmul_eq_mul, mul_one, Finset.card_univ] at hs
  rw [← hii]
  simpa [Set.ncard_eq_toFinset_card', Set.toFinset_card, SimpleGraph.edgeFinset_card] using hs

private def blockSet {k : ℕ} (i : Fin k) : Set (Vertex k) := Set.range (block i)

private def internalAdj {k : ℕ} (M : (graph k).Subgraph) (i : Fin k)
    (v w : Vertex k) : Prop :=
  M.Adj v w ∧ v ∈ blockSet i ∧ w ∈ blockSet i

private def internal {k : ℕ} (M : (graph k).Subgraph) (i : Fin k) :
    (graph k).Subgraph where
  verts := { v | ∃ w, internalAdj M i v w }
  Adj := internalAdj M i
  adj_sub := fun h => M.adj_sub h.1
  edge_vert := fun h => ⟨_, h⟩
  symm := fun _ _ h => ⟨M.symm h.1, h.2.2, h.2.1⟩

private theorem internal_matching {k : ℕ} {M : (graph k).Subgraph}
    (hm : M.IsMatching) (i : Fin k) : (internal M i).IsMatching := by
  intro v hv
  obtain ⟨w, h⟩ := hv
  exact ⟨w, h, fun _ h' => hm.eq_of_adj_left h'.1 h.1⟩

private theorem internal_card {k : ℕ} {M : (graph k).Subgraph}
    (hm : M.IsMatching) (i : Fin k) : (internal M i).verts.ncard ≤ 8 := by
  classical
  have hsub : (internal M i).verts ⊆ blockSet i := by
    rintro _ ⟨_, h⟩
    exact h.2.1
  have h := Set.ncard_le_ncard hsub
  have hcount : (blockSet i).ncard = 9 := by
    rw [show blockSet i = (block i) '' (Set.univ : Set (Fin 9)) by
      simp [blockSet]]
    change (⇑(part i) '' (Set.univ : Set (Fin 9))).ncard = 9
    rw [Set.ncard_image_of_injective _ (part i).injective]
    rw [Set.ncard_eq_toFinset_card']; simp
  rw [hcount, count_verts (internal_matching hm i)] at h
  rw [count_verts (internal_matching hm i)]
  omega

private theorem is_support_lt {k : ℕ} (x : Fin 4) (hx : x.val < 2) :
    aux (k:=k) x ∈ matchSupports k := by
  fin_cases x <;> simp_all [matchSupports]

set_option maxHeartbeats 0 in
theorem matching_upper {k : ℕ} : matchingNumber (graph k) ≤ 4*k+2 := by
  classical
  unfold matchingNumber
  apply csSup_le
  · refine ⟨0, ⊥, ?_, ?_⟩
    · intro v hv
      simp at hv
    · simp
  rintro _ ⟨M, hm, rfl⟩
  let T := (matchSupports k).filter (fun s => s ∈ M.verts)
  let mate : Vertex k → Vertex k := fun s =>
    if h : s ∈ M.verts then Classical.choose (ExistsUnique.exists (hm h)) else s
  have hmate {s w : Vertex k} (h : M.Adj s w) : mate s = w := by
    unfold mate
    rw [dif_pos (M.edge_vert h)]
    exact hm.eq_of_adj_left (Classical.choose_spec (ExistsUnique.exists (hm (M.edge_vert h)))) h
  let I : Fin k → Finset (Vertex k) := fun i => (internal M i).verts.toFinset
  have haux : (matchSupports k).card = 2 := by simp [matchSupports]
  have hT : (T.image mate).card ≤ 2 := by
    calc
      (T.image mate).card ≤ T.card := Finset.card_image_le
      _ ≤ (matchSupports k).card := Finset.card_filter_le _ _
      _ = 2 := haux
  have hmateMem {s w : Vertex k} (hs : s ∈ matchSupports k) (h : M.Adj s w) :
      w ∈ T.image mate := by
    exact Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, M.edge_vert h⟩, hmate h⟩
  have hsub : M.verts.toFinset ⊆ Finset.univ.biUnion I ∪ matchSupports k ∪ T.image mate := by
    intro v hv
    obtain ⟨w, hw, _⟩ := hm (Set.mem_toFinset.mp hv)
    have hadj := M.adj_sub hw
    rcases v with ⟨i,x⟩ | x <;> rcases w with ⟨j,y⟩ | y
    · change i = j ∧ localAdj x y at hadj
      rcases hadj.1 with rfl
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ _, Set.mem_toFinset.mpr
          ⟨block i y, hw, ⟨_, rfl⟩, ⟨_, rfl⟩⟩⟩))
    · change x = Hub ∧ y.val < 2 at hadj
      exact Finset.mem_union_right _ (hmateMem (is_support_lt y hadj.2) (M.symm hw))
    · change y = Hub ∧ x.val < 2 at hadj
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (is_support_lt x hadj.2))
    · by_cases hx : x.val < 2
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (is_support_lt x hx))
      · change x.val + 2 = y.val ∨ y.val + 2 = x.val at hadj
        have hy : y.val < 2 := by omega
        exact Finset.mem_union_right _ (hmateMem (is_support_lt y hy) (M.symm hw))
  have hI : (Finset.univ.biUnion I).card ≤ 8*k := by
    calc
      (Finset.univ.biUnion I).card ≤ ∑ i : Fin k, (I i).card := Finset.card_biUnion_le
      _ ≤ ∑ _ : Fin k, 8 := Finset.sum_le_sum (fun i _ => by
        simpa [I, Set.ncard_eq_toFinset_card'] using internal_card hm i)
      _ = 8*k := by simp [mul_comm]
  have htot : M.verts.toFinset.card ≤ 8*k+4 := by
    calc
      M.verts.toFinset.card ≤ (Finset.univ.biUnion I ∪ matchSupports k ∪ T.image mate).card :=
        Finset.card_le_card hsub
      _ ≤ (Finset.univ.biUnion I ∪ matchSupports k).card + (T.image mate).card := Finset.card_union_le _ _
      _ ≤ ((Finset.univ.biUnion I).card + (matchSupports k).card) + (T.image mate).card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ _ := by omega
  have hvcount := count_verts hm
  rw [Set.ncard_eq_toFinset_card'] at hvcount
  omega

private def localMEdges : List (Fin 9 × Fin 9) := [(1,2),(3,4),(0,5),(6,7)]
private def localMAdj (x y : Fin 9) : Prop := (x,y) ∈ localMEdges ∨ (y,x) ∈ localMEdges
private instance (x y : Fin 9) : Decidable (localMAdj x y) :=
  inferInstanceAs (Decidable (_ ∨ _))

private def matchingAdj {k : ℕ} : Vertex k → Vertex k → Prop
  | .inl (i,x), .inl (j,y) => i = j ∧ localMAdj x y
  | .inl _, .inr _ => False
  | .inr _, .inl _ => False
  | .inr x, .inr y => x.val + 2 = y.val ∨ y.val + 2 = x.val

private def goodVertex {k : ℕ} : Vertex k → Prop
  | .inl (_,x) => x.val < 8
  | .inr _ => True


private theorem existsLocal : ∀ x : Fin 9, x.val < 8 → ∃ y, localMAdj x y := by decide
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem uniqLocal : ∀ x y z : Fin 9, localMAdj x y → localMAdj x z → y = z := by decide
private theorem existsAux : ∀ x : Fin 4, ∃ y : Fin 4, x.val + 2 = y.val ∨ y.val + 2 = x.val :=
  by decide
private theorem uniqAux : ∀ x y z : Fin 4, (x.val + 2 = y.val ∨ y.val + 2 = x.val) →
    (x.val + 2 = z.val ∨ z.val + 2 = x.val) → y = z := by decide


private def chosenMatching (k : ℕ) : (graph k).Subgraph where
  verts := {v | goodVertex v}
  Adj := matchingAdj
  adj_sub := by
    rintro (⟨i,x⟩ | x) (⟨j,y⟩ | y) h
    · exact ⟨h.1, (by decide : ∀ a b, localMAdj a b → localAdj a b) x y h.2⟩
    · exact h.elim
    · exact h.elim
    · exact h
  edge_vert := by
    rintro (⟨i,x⟩ | x) (⟨j,y⟩ | y) h
    · exact (by decide : ∀ a b, localMAdj a b → a.val < 8) x y h.2
    · exact h.elim
    · exact h.elim
    · trivial
  symm := by
    rintro (⟨i,x⟩ | x) (⟨j,y⟩ | y) h
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h.elim
    · exact h.elim
    · exact h.symm

private theorem chosen_isMatching (k : ℕ) : (chosenMatching k).IsMatching := by
  rintro (⟨i,x⟩ | x) hx
  · obtain ⟨y, h⟩ := existsLocal x hx
    refine ⟨block i y, ⟨rfl, h⟩, ?_⟩
    rintro (⟨j,z⟩ | z) hz
    · change i = j ∧ localMAdj x z at hz
      rcases hz.1 with rfl
      exact congrArg (block i) (uniqLocal x z y hz.2 h)
    · exact hz.elim
  · obtain ⟨y, h⟩ := existsAux x
    refine ⟨aux y, h, ?_⟩
    rintro (⟨j,z⟩ | z) hz
    · exact hz.elim
    · exact congrArg (aux (k:=k)) (uniqAux x z y hz h)

private def goodEquiv (k : ℕ) : (chosenMatching k).verts ≃ ((Fin k × Fin 8) ⊕ Fin 4) where
  toFun
    | ⟨.inl (i,x), h⟩ => .inl (i, ⟨x.val, h⟩)
    | ⟨.inr x, _⟩ => .inr x
  invFun
    | .inl (i,x) => ⟨block i ⟨x.val, by omega⟩, x.isLt⟩
    | .inr x => ⟨aux x, trivial⟩
  left_inv := by rintro ⟨⟨i,x⟩ | x, h⟩ <;> rfl
  right_inv := by rintro (⟨i,x⟩ | x) <;> rfl

theorem matching_lower {k : ℕ} : 4*k+2 ≤ matchingNumber (graph k) := by
  classical
  let G := graph k
  let M := chosenMatching k
  letI : Fintype M.verts := Fintype.ofFinite _
  have hc : M.verts.ncard = k*8+4 := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
    simpa using Fintype.card_congr (goodEquiv k)
  have hh := count_verts (chosen_isMatching k)
  change M.verts.ncard = 2 * M.edgeSet.ncard at hh
  rw [hc] at hh
  have hsize : M.edgeSet.ncard = 4*k+2 := by omega
  unfold matchingNumber
  apply le_csSup
  · refine ⟨G.edgeSet.ncard, ?_⟩
    rintro _ ⟨Q, _, rfl⟩
    exact Set.ncard_le_ncard Q.edgeSet_subset
  · exact ⟨M, chosen_isMatching k, hsize⟩

theorem matching_exact (k : ℕ) : matchingNumber (graph k) = 4*k+2 :=
  Nat.le_antisymm matching_upper matching_lower

end Wow392f.Family

