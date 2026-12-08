import FamilyDefs392f

namespace Wow392f.Family
open SimpleGraph Finset
open scoped BigOperators
open Wow392d

def Demand (D : Finset (Fin 9)) : Prop :=
  ∀ v : Fin 9, v ≠ Hub → v ∉ D →
    ∃ a : Fin 9, a ∈ D ∧ ∃ b : Fin 9, b ∈ D ∧ a ≠ b ∧ localAdj v a ∧ localAdj v b

instance (D : Finset (Fin 9)) : Decidable (Demand D) :=
  inferInstanceAs (Decidable (∀ _ : Fin 9, _))

def validLocal (L : List (Fin 9)) : Bool :=
  (List.finRange 9).all (fun v =>
    v == Hub || L.contains v || decide (2 ≤ (L.filter (fun w => decide (localAdj v w))).length))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem local_check :
    (List.finRange 9).sublists.all (fun L =>
      !validLocal L || decide (5 ≤ L.length)) = true := by decide

theorem block_lower (D : Finset (Fin 9)) (hD : Demand D) : 5 ≤ D.card := by
  let L := (List.finRange 9).filter (fun v => decide (v ∈ D))
  have hL (v : Fin 9) : v ∈ L ↔ v ∈ D := by simp [L, List.mem_finRange]
  have hsub : List.Sublist L (List.finRange 9) := List.filter_sublist
  have hnd := (List.nodup_finRange 9).sublist hsub
  have hto : L.toFinset = D := by ext x; simpa using hL x
  have hcard : L.length = D.card := by rw [← List.toFinset_card_of_nodup hnd, hto]
  have hvalid : validLocal L = true := by
    apply List.all_eq_true.mpr
    intro v hv
    by_cases h : v = Hub
    · simp [h]
    by_cases hvD : v ∈ D
    · simp [h, List.contains_iff_mem, (hL _).mpr hvD]
    · obtain ⟨a, ha, b, hb, hne, hva, hvb⟩ := hD v h hvD
      let T := L.filter (fun w => decide (localAdj v w))
      have ha' : a ∈ T := by simp [T, (hL _).mpr ha, hva]
      have hb' : b ∈ T := by simp [T, (hL _).mpr hb, hvb]
      have hpair : ({a,b} : Finset (Fin 9)) ⊆ T.toFinset := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [ha',hb']
      have hc := Finset.card_le_card hpair
      rw [List.toFinset_card_of_nodup (hnd.sublist List.filter_sublist)] at hc
      have hlen : 2 ≤ T.length := by simpa [hne] using hc
      simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem, decide_eq_true_eq]
      exact Or.inr hlen
  have hw := (List.all_eq_true.mp local_check) L (List.mem_sublists.mpr hsub)
  simpa [hvalid, hcard] using hw

def locals (D : Finset (Vertex k)) (i : Fin k) : Finset (Fin 9) :=
  Finset.univ.filter (fun x => block i x ∈ D)

theorem local_demand {k : ℕ} (D : Finset (Vertex k))
    (h : IsTwoDominating (graph k) (D : Set (Vertex k))) (i : Fin k) : Demand (locals D i) := by
  intro v hv hn
  have notD : block i v ∉ (D : Set _) := by
    simpa [locals] using hn
  obtain ⟨a, ha, b, hb, hne, hva, hvb⟩ := h (block i v) notD
  rcases a with ⟨j,a⟩ | a
  · rcases b with ⟨l,b⟩ | b
    · change i = j ∧ localAdj v a at hva
      change i = l ∧ localAdj v b at hvb
      rcases hva.1 with rfl
      rcases hvb.1 with rfl
      exact ⟨a, by simpa [locals] using ha, b, by simpa [locals] using hb,
        fun e => hne (congrArg (block i) e), hva.2, hvb.2⟩
    · exact (hv hvb.1).elim
  · exact (hv hva.1).elim

def leaves (k : ℕ) : Finset (Vertex k) := {aux 2, aux 3}
def fixedSupports (k : ℕ) : Finset (Vertex k) := {aux 0, aux 1}

theorem leaf_neighbors {k : ℕ} (v : Fin 4) (hv : 2 ≤ v.val) :
    ∀ x : Vertex k, (graph k).Adj (aux v) x ↔ x = aux ⟨v.val - 2, by omega⟩ := by
  rintro (⟨i,y⟩ | x)
  · change (y = Hub ∧ v.val < 2) ↔ _
    simp [show ¬v.val < 2 by omega]
  · change (v.val + 2 = x.val ∨ x.val + 2 = v.val) ↔ _
    simp only [Sum.inr.injEq, Fin.ext_iff]
    omega

theorem leaves_in {k : ℕ} (D : Finset (Vertex k))
    (h : IsTwoDominating (graph k) (D : Set (Vertex k))) : leaves k ⊆ D := by
  intro v hv
  simp [leaves] at hv
  have go : ∀ x : Fin 4, 2 ≤ x.val → aux x ∈ D := by
    intro x hx
    by_contra hn
    obtain ⟨a, _, b, _, hne, ha, hb⟩ := h (aux x) hn
    exact hne (((leaf_neighbors x hx _).mp ha).trans ((leaf_neighbors x hx _).mp hb).symm)
  rcases hv with rfl | rfl
  · exact go 2 (by decide)
  · exact go 3 (by decide)

theorem lower_count {k : ℕ} (D : Finset (Vertex k))
    (h : IsTwoDominating (graph k) (D : Set (Vertex k))) : 5*k+2 ≤ D.card := by
  classical
  let F : Fin k → Finset (Vertex k) := fun i => (locals D i).map (part i)
  have hpair : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint F := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    rintro w hw hw'
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hw
    obtain ⟨b, _, hb⟩ := Finset.mem_map.mp hw'
    exact hij ((Prod.mk.inj (Sum.inl.inj hb)).1.symm)
  have hsub : Finset.univ.biUnion F ⊆ D := by
    intro w hw
    obtain ⟨i, _, hw⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hw
    simpa [locals] using ha
  have hdis : Disjoint (Finset.univ.biUnion F) (leaves k) := by
    apply Finset.disjoint_left.mpr
    rintro w hw hw'
    obtain ⟨i, _, hw⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hw
    simp [leaves] at hw'
  have hl : (leaves k).card = 2 := by simp [leaves]
  have hu := Finset.card_le_card (Finset.union_subset hsub (leaves_in D h))
  rw [Finset.card_union_of_disjoint hdis, hl, Finset.card_biUnion hpair] at hu
  have hsum : 5*k ≤ ∑ i : Fin k, (F i).card := by
    simpa [mul_comm] using
      (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k))) (f := fun _ => 5)
        (g := fun i => (F i).card)
        (fun i _ => by simpa [F] using block_lower (locals D i) (local_demand D h i)))
  omega


def localChosen : Finset (Fin 9) := {0,1,2,3,7}

def blockChosen (k : ℕ) : Finset (Vertex k) :=
  (Finset.univ.product localChosen).map ⟨Sum.inl, Sum.inl_injective⟩

def chosen (k : ℕ) : Finset (Vertex k) := blockChosen k ∪ leaves k

theorem chosen_block_mem {k : ℕ} (i : Fin k) (x : Fin 9) :
    block i x ∈ chosen k ↔ x ∈ localChosen := by
  simp [chosen, blockChosen, leaves, Finset.mem_map]

theorem local_upper : ∀ v : Fin 9, v ∉ localChosen →
    ∃ a : Fin 9, a ∈ localChosen ∧ ∃ b : Fin 9, b ∈ localChosen ∧
      a ≠ b ∧ localAdj v a ∧ localAdj v b := by decide

theorem chosen_is_dom {k : ℕ} (hk : 0 < k) :
    IsTwoDominating (graph k) (chosen k : Set (Vertex k)) := by
  classical
  rintro (⟨i,v⟩ | v) hn
  · have hv : v ∉ localChosen := fun h => hn ((chosen_block_mem i v).mpr h)
    obtain ⟨a, ha, b, hb, ne, hva, hvb⟩ := local_upper v hv
    exact ⟨block i a, (chosen_block_mem i a).mpr ha, block i b, (chosen_block_mem i b).mpr hb,
      (part i).injective.ne ne, ⟨rfl,hva⟩, ⟨rfl,hvb⟩⟩
  · have hv : v.val < 2 := by
      have hh : ∀ x : Fin 4, x.val ≥ 2 → x = 2 ∨ x = 3 := by decide
      by_contra hn'
      rcases hh v (by omega) with rfl | rfl <;> exact hn (by simp [chosen, leaves])
    let j : Fin k := ⟨0,hk⟩
    let w : Fin 4 := ⟨v.val+2,by omega⟩
    have hw : w = 2 ∨ w = 3 := (by decide : ∀ x : Fin 4, x.val ≥ 2 → x = 2 ∨ x = 3) w (by simp [w])
    have hm : aux w ∈ chosen k := by rcases hw with hh | hh <;> simp [chosen, leaves, hh]
    exact ⟨aux w, hm, block j Hub, (chosen_block_mem _ _).mpr (by decide), by simp,
      Or.inl rfl, ⟨rfl,hv⟩⟩

theorem chosen_card (k : ℕ) : (chosen k).card = 5*k+2 := by
  classical
  have hd : Disjoint (blockChosen k) (leaves k) := by
    apply Finset.disjoint_left.mpr
    intro v hv hl
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
    simp [leaves] at hl
  rw [chosen, Finset.card_union_of_disjoint hd]
  simp [blockChosen, localChosen, leaves, mul_comm]

theorem gamma_exact {k : ℕ} (hk : 0 < k) :
    twoDominationNumber (graph k) = 5*k+2 := by
  classical
  unfold twoDominationNumber
  apply le_antisymm
  · apply Nat.sInf_le
    refine ⟨(chosen k : Set (Vertex k)), chosen_is_dom hk, ?_⟩
    simpa using chosen_card k
  · have hb : {n : ℕ | ∃ D : Set (Vertex k), IsTwoDominating (graph k) D ∧ D.ncard = n}.Nonempty :=
      ⟨_, Set.univ, by simp [IsTwoDominating], rfl⟩
    apply le_csInf hb
    rintro n ⟨D, hD, rfl⟩
    have hf := lower_count D.toFinset (by simpa using hD)
    simpa [Set.ncard_eq_toFinset_card'] using hf

def localGraph : SimpleGraph (Fin 9) where
  Adj := localAdj
  symm := fun _ _ h => h.symm
  loopless := by
    exact (by decide : ∀ v : Fin 9, ¬ localAdj v v)

def localHom {k : ℕ} (i : Fin k) : localGraph →g graph k :=
  ⟨block i, fun h => ⟨rfl,h⟩⟩

theorem local_reaches_hub (x : Fin 9) : localGraph.Reachable Hub x := by
  have yes {x y : Fin 9} (h : localAdj x y) : localGraph.Reachable x y :=
    SimpleGraph.Adj.reachable h
  have h6 : localGraph.Reachable Hub 6 := yes (by decide)
  have h8 : localGraph.Reachable Hub 8 := yes (by decide)
  have h0 : localGraph.Reachable Hub 0 := h6.trans (yes (by decide))
  have h1 : localGraph.Reachable Hub 1 := h8.trans (yes (by decide))
  fin_cases x
  · exact h0
  · exact h1
  · exact h1.trans (yes (by decide))
  · exact h1.trans (yes (by decide))
  · exact h0.trans (yes (by decide))
  · exact h0.trans (yes (by decide))
  · exact h6
  · exact SimpleGraph.Reachable.rfl
  · exact h8

theorem connected {k : ℕ} (hk : 0 < k) : (graph k).Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨aux 0, ?_⟩
  let i : Fin k := ⟨0,hk⟩
  have step {v w : Vertex k} (h : adj v w) : (graph k).Reachable v w :=
    SimpleGraph.Adj.reachable h
  have h1 : (graph k).Reachable (aux 0) (aux 1) :=
    (step (v := aux 0) (w := block i Hub) ⟨rfl,by decide⟩).trans (step ⟨rfl,by decide⟩)
  rintro (⟨j,v⟩ | v)
  · exact (step (v := aux 0) (w := block j Hub) ⟨rfl,by decide⟩).trans
      ((local_reaches_hub v).map (localHom j))
  · fin_cases v
    · exact SimpleGraph.Reachable.rfl
    · exact h1
    · exact step (Or.inl rfl)
    · exact h1.trans (step (Or.inl rfl))

end Wow392f.Family
