import FamilyDefs392f
import Mathlib.Data.Set.Card

namespace Wow392f.Family
open SimpleGraph Finset
open Wow392d

private def localNeighbors (x : Fin 9) : Finset (Fin 9) :=
  Finset.univ.filter (localAdj x)

private theorem local_neighbors {k : ℕ} (i : Fin k) (x : Fin 9) (hx : x ≠ Hub) :
    (graph k).neighborSet (block i x) =
      ↑((localNeighbors x).map (part i)) := by
  ext v
  rcases v with ⟨j,y⟩ | y
  · change (i = j ∧ localAdj x y) ↔ Sum.inl (j,y) ∈ (localNeighbors x).map (part i)
    simp [localNeighbors, part, eq_comm, and_comm]
  · change (x = Hub ∧ y.val < 2) ↔ Sum.inr y ∈ (localNeighbors x).map (part i)
    simp [hx, part]

private theorem local_degree (x : Fin 9) :
    (localNeighbors x).card =
      if x = 6 ∨ x = 7 ∨ x = 8 then 2 else 3 := by
  fin_cases x <;> decide

private theorem block_degree_nonhub {k : ℕ} (i : Fin k) (x : Fin 9) (hx : x ≠ Hub) :
    ((graph k).neighborSet (block i x)).ncard =
      if x = 6 ∨ x = 8 then 2 else 3 := by
  rw [local_neighbors i x hx, Set.ncard_coe_Finset, Finset.card_map, local_degree]
  simp [hx]

private theorem hub_degree_ge3 {k : ℕ} (i : Fin k) :
    3 ≤ ((graph k).neighborSet (block i Hub)).ncard := by
  let T : Finset (Vertex k) := {block i 6, block i 8, aux 0}
  have hc : T.card = 3 := by simp [T, block, aux]
  have hs : (T : Set (Vertex k)) ⊆ (graph k).neighborSet (block i Hub) := by
    intro v hv
    rcases (show v = block i 6 ∨ v = block i 8 ∨ v = aux 0 from by
      simpa [T] using hv) with rfl | rfl | rfl
    · exact ⟨rfl, by decide⟩
    · exact ⟨rfl, by decide⟩
    · exact ⟨rfl, by decide⟩
  have h := Set.ncard_le_ncard hs
  simpa [Set.ncard_coe_Finset, hc] using h

private def mate (x : Fin 4) (hx : x.val < 2) : Fin 4 :=
  ⟨x.val + 2, by omega⟩

private theorem support_degree_ge3 {k : ℕ} (hk : 3 ≤ k) (x : Fin 4) (hx : x.val < 2) :
    3 ≤ ((graph k).neighborSet (aux x)).ncard := by
  let i : Fin k := ⟨0, by omega⟩
  let j : Fin k := ⟨1, by omega⟩
  let T : Finset (Vertex k) := {block i Hub, block j Hub, aux (mate x hx)}
  have hc : T.card = 3 := by simp [T, block, aux, i, j]
  have hs : (T : Set (Vertex k)) ⊆ (graph k).neighborSet (aux x) := by
    intro v hv
    rcases (show v = block i Hub ∨ v = block j Hub ∨ v = aux (mate x hx) from by
      simpa [T] using hv) with rfl | rfl | rfl
    · exact ⟨rfl, hx⟩
    · exact ⟨rfl, hx⟩
    · exact Or.inl rfl
  have h := Set.ncard_le_ncard hs
  simpa [Set.ncard_coe_Finset, hc] using h

private def itsSupport (x : Fin 4) : Fin 4 := ⟨x.val - 2, by omega⟩

private theorem leaf_neighbors {k : ℕ} (x : Fin 4) (hx : 2 ≤ x.val) :
    (graph k).neighborSet (aux x) = {aux (itsSupport x)} := by
  ext v
  rcases v with ⟨j,y⟩ | y
  · change (y = Hub ∧ x.val < 2) ↔ Sum.inl (j,y) = Sum.inr (itsSupport x)
    simp only [reduceCtorEq, iff_false]
    rintro ⟨_, h⟩
    omega
  · change (x.val + 2 = y.val ∨ y.val + 2 = x.val) ↔
      Sum.inr y = Sum.inr (itsSupport x)
    simp only [Sum.inr.injEq]
    rw [← Fin.val_inj]
    change (x.val + 2 = y.val ∨ y.val + 2 = x.val) ↔ y.val = x.val - 2
    omega

private theorem leaf_degree {k : ℕ} (x : Fin 4) (hx : 2 ≤ x.val) :
    ((graph k).neighborSet (aux x)).ncard = 1 := by
  rw [leaf_neighbors x hx, Set.ncard_singleton]

private abbrev leafSet (k : ℕ) : Set (Vertex k) := {aux 2, aux 3}
private abbrev supportSet (k : ℕ) : Set (Vertex k) := {aux 0, aux 1}

private theorem positive_degree {k : ℕ} (hk : 3 ≤ k) (v : Vertex k) :
    1 ≤ ((graph k).neighborSet v).ncard := by
  rcases v with ⟨i,x⟩ | x
  · change 1 ≤ ((graph k).neighborSet (block i x)).ncard
    by_cases hx : x = Hub
    · subst x
      exact le_trans (by decide) (hub_degree_ge3 i)
    · rw [block_degree_nonhub i x hx]
      split <;> decide
  · change 1 ≤ ((graph k).neighborSet (aux x)).ncard
    by_cases hx : x.val < 2
    · exact le_trans (by decide) (support_degree_ge3 hk x hx)
    · rw [leaf_degree x (by omega)]

private theorem min_degree_one {k : ℕ} (hk : 3 ≤ k) :
    minimumDegree (graph k) = 1 := by
  apply le_antisymm
  · unfold minimumDegree
    exact csInf_le (OrderBot.bddBelow _) ⟨aux 2, leaf_degree 2 (by decide)⟩
  · unfold minimumDegree
    exact le_csInf ⟨1, ⟨aux 2, leaf_degree 2 (by decide)⟩⟩ (by
      rintro _ ⟨v, rfl⟩
      exact positive_degree hk v)

theorem minimumDegreeVertices_eq_aux {k : ℕ} (hk : 3 ≤ k) :
    minimumDegreeVertices (graph k) = ({aux 2, aux 3} : Set (Vertex k)) := by
  ext v
  change ((graph k).neighborSet v).ncard = minimumDegree (graph k) ↔ v ∈ leafSet k
  rw [min_degree_one hk]
  rcases v with ⟨i,x⟩ | x
  · change ((graph k).neighborSet (block i x)).ncard = 1 ↔ block i x ∈ leafSet k
    have hn : ((graph k).neighborSet (block i x)).ncard ≠ 1 := by
      by_cases hx : x = Hub
      · subst x
        have h := hub_degree_ge3 i
        omega
      · rw [block_degree_nonhub i x hx]
        split <;> decide
    simp [hn, leafSet, block, aux]
  · change ((graph k).neighborSet (aux x)).ncard = 1 ↔ aux x ∈ leafSet k
    fin_cases x
    · have h := support_degree_ge3 hk 0 (by decide)
      have h' : ((graph k).neighborSet (aux 0)).ncard ≠ 1 := by omega
      simp [h', leafSet, aux]
    · have h := support_degree_ge3 hk 1 (by decide)
      have h' : ((graph k).neighborSet (aux 1)).ncard ≠ 1 := by omega
      simp [h', leafSet, aux]
    · change ((graph k).neighborSet (aux 2)).ncard = 1 ↔ aux (k:=k) 2 ∈ leafSet k
      rw [leaf_degree 2 (by decide)]
      simp [leafSet]
    · change ((graph k).neighborSet (aux 3)).ncard = 1 ↔ aux (k:=k) 3 ∈ leafSet k
      rw [leaf_degree 3 (by decide)]
      simp [leafSet]

theorem minimumDegreeNeighbors_eq_aux {k : ℕ} (hk : 3 ≤ k) :
    neighbors (graph k) (minimumDegreeVertices (graph k)) = ({aux 0, aux 1} : Set (Vertex k)) := by
  rw [minimumDegreeVertices_eq_aux hk]
  ext v
  change (∃ x ∈ leafSet k, (graph k).Adj v x) ↔ v ∈ supportSet k
  have ex : (∃ x ∈ leafSet k, (graph k).Adj v x) ↔
      (graph k).Adj (aux 2) v ∨ (graph k).Adj (aux 3) v := by
    constructor
    · rintro ⟨x, hx, h⟩
      have h' : x = aux 2 ∨ x = aux 3 := by simpa [leafSet] using hx
      rcases h' with rfl | rfl
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    · rintro (h | h)
      · exact ⟨aux 2, by simp [leafSet], h.symm⟩
      · exact ⟨aux 3, by simp [leafSet], h.symm⟩
  rw [ex]
  change v ∈ (graph k).neighborSet (aux 2) ∨
      v ∈ (graph k).neighborSet (aux 3) ↔ v ∈ supportSet k
  rw [leaf_neighbors 2 (by decide), leaf_neighbors 3 (by decide)]
  have h2 : itsSupport 2 = 0 := by decide
  have h3 : itsSupport 3 = 1 := by decide
  simp [h2, h3, supportSet]

private theorem block_supports_inter {k : ℕ} (i : Fin k) (x : Fin 9) :
    ((graph k).neighborSet (block i x) ∩ supportSet k).ncard =
      if x = Hub then 2 else 0 := by
  by_cases hx : x = Hub
  · have he : (graph k).neighborSet (block i x) ∩ supportSet k = supportSet k := by
      ext v
      constructor
      · exact fun h => h.2
      · intro hv
        refine ⟨?_, hv⟩
        have h : v = aux 0 ∨ v = aux 1 := by simpa [supportSet] using hv
        rcases h with rfl | rfl
        · exact ⟨hx, by decide⟩
        · exact ⟨hx, by decide⟩
    rw [he, if_pos hx]
    have hn : (aux (k:=k) 0) ≠ aux 1 := by simp [aux]
    simp [supportSet, Set.ncard_pair, hn]
  · have he : (graph k).neighborSet (block i x) ∩ supportSet k = ∅ := by
      ext v
      constructor
      · intro h
        have h' : v = aux 0 ∨ v = aux 1 := by simpa [supportSet] using h.2
        rcases h' with rfl | rfl
        · exact (hx h.1.1).elim
        · exact (hx h.1.1).elim
      · exact fun h => h.elim
    simp [he, hx]

private theorem aux_supports_inter {k : ℕ} (x : Fin 4) :
    ((graph k).neighborSet (aux x) ∩ supportSet k).ncard =
      if x.val < 2 then 0 else 1 := by
  by_cases hx : x.val < 2
  · have he : (graph k).neighborSet (aux x) ∩ supportSet k = ∅ := by
      ext v
      constructor
      · intro h
        have h' : v = aux 0 ∨ v = aux 1 := by simpa [supportSet] using h.2
        rcases h' with rfl | rfl
        · have ha := h.1
          change x.val + 2 = 0 ∨ 0 + 2 = x.val at ha
          omega
        · have ha := h.1
          change x.val + 2 = 1 ∨ 1 + 2 = x.val at ha
          omega
      · exact fun h => h.elim
    simp [he, hx]
  · have hs : aux (itsSupport x) ∈ supportSet k := by
      fin_cases x
      · exact (hx (by decide)).elim
      · exact (hx (by decide)).elim
      · simp [supportSet, itsSupport]
      · simp [supportSet, itsSupport]
    have he : ({aux (k:=k) (itsSupport x)} : Set (Vertex k)) ∩ supportSet k =
        {aux (itsSupport x)} := Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hs)
    rw [leaf_neighbors x (by omega), he, Set.ncard_singleton]
    simp [hx]

theorem singletonMinimumDegreeNeighbors_eq_aux {k : ℕ} (hk : 3 ≤ k) :
    {v | ((graph k).neighborSet v ∩
      neighbors (graph k) (minimumDegreeVertices (graph k))).ncard = 1} =
      ({aux 2, aux 3} : Set (Vertex k)) := by
  rw [minimumDegreeNeighbors_eq_aux hk]
  ext v
  change ((graph k).neighborSet v ∩ supportSet k).ncard = 1 ↔ v ∈ leafSet k
  rcases v with ⟨i,x⟩ | x
  · change ((graph k).neighborSet (block i x) ∩ supportSet k).ncard = 1 ↔
      block i x ∈ leafSet k
    rw [block_supports_inter]
    split <;> simp [leafSet, block, aux]
  · change ((graph k).neighborSet (aux x) ∩ supportSet k).ncard = 1 ↔ aux x ∈ leafSet k
    rw [aux_supports_inter]
    fin_cases x <;> simp [leafSet, aux]

theorem single_exact {k : ℕ} (hk : 3 ≤ k) :
    {v | ((graph k).neighborSet v ∩
      neighbors (graph k) (minimumDegreeVertices (graph k))).ncard = 1}.ncard = 2 := by
  rw [singletonMinimumDegreeNeighbors_eq_aux hk]
  simp [Set.ncard_pair, aux]

private theorem block_degree_two {k : ℕ} (i : Fin k) (x : Fin 9) :
    ((graph k).neighborSet (block i x)).ncard = 2 ↔ x = 6 ∨ x = 8 := by
  by_cases h : x = Hub
  · subst x
    have hi := hub_degree_ge3 i
    have hj : ((graph k).neighborSet (block i Hub)).ncard ≠ 2 := by omega
    simp [hj, Hub]
  · rw [block_degree_nonhub i x h]
    by_cases q : x = 6 ∨ x = 8 <;> simp [q]

private theorem aux_not_degree_two {k : ℕ} (hk : 3 ≤ k) (x : Fin 4) :
    ((graph k).neighborSet (aux x)).ncard ≠ 2 := by
  by_cases h : x.val < 2
  · have hh := support_degree_ge3 hk x h
    omega
  · rw [leaf_degree x (by omega)]
    decide

theorem degreeTwo_iff {k : ℕ} (hk : 3 ≤ k) (v : Vertex k) :
    ((graph k).neighborSet v).ncard = 2 ↔
      ∃ i : Fin k, v = block i 6 ∨ v = block i 8 := by
  rcases v with ⟨i,x⟩ | x
  · change ((graph k).neighborSet (block i x)).ncard = 2 ↔ _
    rw [block_degree_two]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨i, Or.inl rfl⟩
      · exact ⟨i, Or.inr rfl⟩
    · rintro ⟨j, h | h⟩
      · exact Or.inl (Prod.mk.inj (Sum.inl.inj h)).2
      · exact Or.inr (Prod.mk.inj (Sum.inl.inj h)).2
  · change ((graph k).neighborSet (aux x)).ncard = 2 ↔ _
    simp [aux_not_degree_two hk x, block, aux]

private abbrev secondSet (k : ℕ) : Set (Vertex k) :=
  neighbors (graph k) {v | ((graph k).neighborSet v).ncard = 2}

private theorem secondSet_iff_aux {k : ℕ} (hk : 3 ≤ k) (v : Vertex k) :
    v ∈ secondSet k ↔ ∃ i : Fin k,
      (graph k).Adj v (block i 6) ∨ (graph k).Adj v (block i 8) := by
  constructor
  · rintro ⟨w, hw, hvw⟩
    obtain ⟨i, h | h⟩ := (degreeTwo_iff hk w).mp hw
    · exact ⟨i, Or.inl (h ▸ hvw)⟩
    · exact ⟨i, Or.inr (h ▸ hvw)⟩
  · rintro ⟨i, h | h⟩
    · exact ⟨_, (degreeTwo_iff hk _).mpr ⟨i, Or.inl rfl⟩, h⟩
    · exact ⟨_, (degreeTwo_iff hk _).mpr ⟨i, Or.inr rfl⟩, h⟩

theorem degreeTwoNeighbors_iff {k : ℕ} (hk : 3 ≤ k) (v : Vertex k) :
    v ∈ secondSet k ↔ ∃ i : Fin k, v = block i 0 ∨ v = block i 1 ∨ v = block i 7 := by
  rw [secondSet_iff_aux hk v]
  rcases v with ⟨i,x⟩ | x
  · change (∃ j : Fin k, (i = j ∧ localAdj x 6) ∨ (i = j ∧ localAdj x 8)) ↔
      ∃ j : Fin k, block i x = block j 0 ∨ block i x = block j 1 ∨ block i x = block j 7
    have hp : (localAdj x 6 ∨ localAdj x 8) ↔ x = 0 ∨ x = 1 ∨ x = 7 :=
      (by decide : ∀ z : Fin 9, (localAdj z 6 ∨ localAdj z 8) ↔ z = 0 ∨ z = 1 ∨ z = 7) x
    constructor
    · rintro ⟨j, h | h⟩
      · rcases hp.mp (Or.inl h.2) with rfl | rfl | rfl
        · exact ⟨i, Or.inl rfl⟩
        · exact ⟨i, Or.inr (Or.inl rfl)⟩
        · exact ⟨i, Or.inr (Or.inr rfl)⟩
      · rcases hp.mp (Or.inr h.2) with rfl | rfl | rfl
        · exact ⟨i, Or.inl rfl⟩
        · exact ⟨i, Or.inr (Or.inl rfl)⟩
        · exact ⟨i, Or.inr (Or.inr rfl)⟩
    · rintro ⟨j, h | h | h⟩
      · rcases hp.mpr (Or.inl (Prod.mk.inj (Sum.inl.inj h)).2) with h' | h'
        · exact ⟨i, Or.inl ⟨rfl, h'⟩⟩
        · exact ⟨i, Or.inr ⟨rfl, h'⟩⟩
      · rcases hp.mpr (Or.inr (Or.inl (Prod.mk.inj (Sum.inl.inj h)).2)) with h' | h'
        · exact ⟨i, Or.inl ⟨rfl, h'⟩⟩
        · exact ⟨i, Or.inr ⟨rfl, h'⟩⟩
      · rcases hp.mpr (Or.inr (Or.inr (Prod.mk.inj (Sum.inl.inj h)).2)) with h' | h'
        · exact ⟨i, Or.inl ⟨rfl, h'⟩⟩
        · exact ⟨i, Or.inr ⟨rfl, h'⟩⟩
  · change (∃ j : Fin k, ((6 : Fin 9) = Hub ∧ x.val < 2) ∨
      ((8 : Fin 9) = Hub ∧ x.val < 2)) ↔ _
    simp [block, aux, Hub]

private theorem secondSet_no_edge {k : ℕ} (hk : 3 ≤ k)
    {v w : Vertex k} (hv : v ∈ secondSet k) (hw : w ∈ secondSet k) :
    ¬ (graph k).Adj v w := by
  have hp : ∀ x y : Fin 9, (x = 0 ∨ x = 1 ∨ x = 7) →
      (y = 0 ∨ y = 1 ∨ y = 7) → ¬ localAdj x y := by decide
  obtain ⟨i, rfl | rfl | rfl⟩ := (degreeTwoNeighbors_iff hk v).mp hv <;>
    obtain ⟨j, rfl | rfl | rfl⟩ := (degreeTwoNeighbors_iff hk w).mp hw <;>
    intro h <;> exact (hp _ _ (by decide) (by decide)) h.2

theorem second_exact {k : ℕ} (hk : 3 ≤ k) :
    matchingNumber (restrictGraph (graph k) (secondSet k)) = 0 := by
  unfold matchingNumber
  apply le_antisymm _ (Nat.zero_le _)
  apply csSup_le
  · refine ⟨(⊥ : (restrictGraph (graph k) (secondSet k)).Subgraph).edgeSet.ncard,
      ⟨⊥, ?_, rfl⟩⟩
    intro v hv
    simp at hv
  · rintro n ⟨M, _, rfl⟩
    have hEmpty : M.edgeSet = ∅ := by
      ext e
      induction e using Sym2.inductionOn with
      | _ v w =>
        change M.Adj v w ↔ False
        constructor
        · intro h
          have h' := M.adj_sub h
          exact secondSet_no_edge hk h'.2.1 h'.2.2 h'.1
        · exact False.elim
    simp [hEmpty]

end Wow392f.Family
