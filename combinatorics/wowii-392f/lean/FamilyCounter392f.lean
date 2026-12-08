import Family392f
import FamilyMatch392f
import Leafless392f
import FamilyInvariants392f

namespace Wow392f.Family
open Wow392d Classical

theorem order (k : ℕ) : Fintype.card (Vertex k) = 9*k+4 := by
  simp [Vertex, mul_comm]

theorem family_parameters {k : ℕ} (hk : 3 ≤ k) :
    (graph k).Connected ∧ Fintype.card (Vertex k) = 9*k+4 ∧
    twoDominationNumber (graph k) = 5*k+2 ∧
    matchingNumber (graph k) = 4*k+2 ∧
    matchingNumber ((graph k).induce (degreeTwoNeighbors (graph k))) = 0 ∧
    (singleMinNeighbor (graph k)).ncard = 2 := by
  refine ⟨connected (by omega), order k, gamma_exact (by omega), matching_exact k, ?_, ?_⟩
  · rw [← matchingNumber_restrict_eq_induce]
    exact second_exact hk
  · exact single_exact hk

theorem family_gap {k : ℕ} (hk : 3 ≤ k) :
    twoDominationNumber (graph k) -
      (matchingNumber (graph k) +
      matchingNumber ((graph k).induce (degreeTwoNeighbors (graph k))) +
      (singleMinNeighbor (graph k)).ncard) = k-2 := by
  obtain ⟨_, _, h₁, h₂, h₃, h₄⟩ := family_parameters hk
  rw [h₁, h₂, h₃, h₄]
  omega

theorem family_counterexample {k : ℕ} (hk : 3 ≤ k) :
    matchingNumber (graph k) +
      matchingNumber ((graph k).induce (degreeTwoNeighbors (graph k))) +
      (singleMinNeighbor (graph k)).ncard < twoDominationNumber (graph k) := by
  obtain ⟨_, _, h₁, h₂, h₃, h₄⟩ := family_parameters hk
  rw [h₁, h₂, h₃, h₄]
  omega

theorem counterexample31 :
    (graph 3).Connected ∧ Fintype.card (Vertex 3) = 31 ∧
    twoDominationNumber (graph 3) = 17 ∧ matchingNumber (graph 3) = 14 ∧
    matchingNumber ((graph 3).induce (degreeTwoNeighbors (graph 3))) = 0 ∧
    (singleMinNeighbor (graph 3)).ncard = 2 :=
  family_parameters (k := 3) (by decide)

/-- Formal statement of UHD WOWII #392f, with the canonical induced graph. -/
def Conjecture : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    2 < Fintype.card V →
    twoDominationNumber G ≤ matchingNumber G +
      matchingNumber (G.induce (degreeTwoNeighbors G)) + (singleMinNeighbor G).ncard

theorem not_conjecture : ¬ Conjecture := by
  intro C
  have h31 : 2 < Fintype.card (Vertex 3) := by rw [order]; decide
  exact (not_le_of_gt (family_counterexample (k := 3) (by decide)))
    (C (Vertex 3) (graph 3) (connected (by decide)) h31)

#print axioms family_parameters
#print axioms family_gap
#print axioms counterexample31
#print axioms not_conjecture

end Wow392f.Family
