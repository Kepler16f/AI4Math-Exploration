import DemandCore392
import HallCover392

namespace Wow392d

theorem mixed_demand {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (Q W : V → Prop)
    (hQ : ∀ v w, Q v → Q w → ¬G.Adj v w)
    (hW : ∀ v, W v → ∃ w, G.Adj v w) :
    ∃ (D : Finset V) (M : G.Subgraph), M.IsMatching ∧ D.card ≤ M.edgeSet.ncard ∧
      (∀ v, v ∉ D → W v → ∃ w ∈ D, G.Adj v w) ∧
      (∀ v w, v ∉ D → Q v → G.Adj v w → w ∈ D) :=
  mixedDemandOfHallCover G hallCover Q W hQ hW

end Wow392d
