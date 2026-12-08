import Wow392d

/-! Transport the edge-masked matching number in the main proof to
the canonical subtype-induced graph, without changing the invariant. -/
namespace Wow392d
open SimpleGraph
universe u
variable {V : Type u} [Fintype V]

private theorem maxBounds {W : Type*} [Fintype W] (G : SimpleGraph W) :
    BddAbove {n : ℕ | ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = n} := by
  refine ⟨G.edgeSet.ncard, ?_⟩
  intro n hn
  obtain ⟨M, _, rfl⟩ := hn
  exact Set.ncard_le_ncard M.edgeSet_subset

private theorem witnessLe {W : Type*} [Fintype W] (G : SimpleGraph W)
    (M : G.Subgraph) (hM : M.IsMatching) : M.edgeSet.ncard ≤ matchingNumber G := by
  unfold matchingNumber
  exact le_csSup (maxBounds G) ⟨M, hM, rfl⟩

private theorem maxWitness {W : Type*} [Fintype W] (G : SimpleGraph W) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = matchingNumber G := by
  unfold matchingNumber
  apply Nat.sSup_mem _ (maxBounds G)
  refine ⟨(⊥ : G.Subgraph).edgeSet.ncard, ⟨⊥, ?_, rfl⟩⟩
  intro v hv
  simp at hv

private theorem matching_map_card {W Z : Type*} {G : SimpleGraph W} {H : SimpleGraph Z}
    (f : G →g H) (hf : Function.Injective f) (M : G.Subgraph) :
    (M.map f).edgeSet.ncard = M.edgeSet.ncard := by
  rw [Subgraph.edgeSet_map]
  exact Set.ncard_image_of_injOn ((Sym2.map.injective hf).injOn)

/-- A matching is not affected by adding isolated vertices outside the
vertex set of an induced subgraph. -/
theorem matchingNumber_restrict_eq_induce (G : SimpleGraph V) (X : Set V) :
    matchingNumber (restrictGraph G X) = matchingNumber (G.induce X) := by
  classical
  letI : Fintype X := Fintype.ofFinite _
  apply le_antisymm
  · obtain ⟨M, hM, hmax⟩ := maxWitness (restrictGraph G X)
    have hverts : M.verts ⊆ X := by
      intro v hv
      obtain ⟨w, hw, _⟩ := hM hv
      exact (M.adj_sub hw).2.1
    let f : M.coe →g G.induce X :=
      { toFun := fun v => ⟨v.val, hverts v.property⟩
        map_rel' := fun h => (M.adj_sub h).1 }
    have hf : Function.Injective f := by
      intro a b h
      exact Subtype.ext (congrArg (fun z : X => z.val) h)
    have hTop : (⊤ : M.coe.Subgraph).IsMatching := by
      intro v _
      obtain ⟨w, hw, hu⟩ := hM v.property
      refine ⟨⟨w, hw.snd_mem⟩, hw, ?_⟩
      intro z hz
      exact Subtype.ext (hu z.val hz)
    have hcard : M.coe.edgeSet.ncard = M.edgeSet.ncard := by
      rw [← M.image_coe_edgeSet_coe]
      symm
      exact Set.ncard_image_of_injOn ((Sym2.map.injective Subtype.val_injective).injOn)
    have hbound := witnessLe (G.induce X) ((⊤ : M.coe.Subgraph).map f) (hTop.map f hf)
    rw [matching_map_card f hf, Subgraph.edgeSet_top, hcard, hmax] at hbound
    exact hbound
  · obtain ⟨M, hM, hmax⟩ := maxWitness (G.induce X)
    let f : G.induce X →g restrictGraph G X :=
      { toFun := Subtype.val
        map_rel' := fun {v w} h => ⟨h, v.property, w.property⟩ }
    have hf : Function.Injective f := Subtype.val_injective
    have hbound := witnessLe (restrictGraph G X) (M.map f) (hM.map f hf)
    rw [matching_map_card f hf, hmax] at hbound
    exact hbound

/-- #392d using Mathlib's canonical induced graph. -/
theorem conjecture392d_induced (G : SimpleGraph V) (hc : G.Connected)
    (hn : 2 < Fintype.card V) :
    twoDominationNumber G ≤ matchingNumber G +
      matchingNumber (G.induce (neighbors G (supports G))ᶜ) +
      (minimumDegreeVertices G).ncard := by
  rw [← matchingNumber_restrict_eq_induce]
  exact conjecture392d G hc hn

#print axioms conjecture392d_induced
end Wow392d
