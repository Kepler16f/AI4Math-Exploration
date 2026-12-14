import Bounded31
import Finish
import LowerBridge
import StoneInputs

/-!
# Machine-checked statements for rank 31 of Erdős problem 616

The new proof and the classical lower bound are checked by Lean. The
geometric inputs from Stone are explicit propositional arguments, not axioms.
-/
namespace Rank31
open Finset
variable {α : Type*} [DecidableEq α]

/-- An upper-bound interface that does not assume a finite ground type.
Here the two geometric consequences are provided for finite families only;
finite avoidance compactness transfers the conclusion to arbitrary families. -/
theorem upper_of_finite_geometry
    (geom : ∀ F : Finset (Finset α), Uniform (↑F : Set (Finset α)) → Local (↑F : Set (Finset α)) → Avoids (↑F : Set (Finset α)) →
      (∃ R ∈ (↑F : Set (Finset α)), ∃ E : Fin 7 → Finset α,
        (∀ i, E i ∈ (↑F : Set (Finset α))) ∧ (RepeatOn R E).card ≤ 6) ∧
      (∀ {R G : Finset α} {E : Fin 7 → Finset α},
        R ∈ (↑F : Set (Finset α)) → G ∈ (↑F : Set (Finset α)) →
        (R ∩ G).card = 7 → Star (↑F : Set (Finset α)) R G E → 8 ≤ (RepeatOn R E).card))
    {F : Set (Finset α)} (hU : Uniform F) (hL : Local F) :
    ∃ T : Finset α, T.card ≤ 6 ∧ Hits T F := by
  rcases avoids_or_cover F with hA | hC
  · exfalso
    obtain ⟨S, sub, hav⟩ := finite_avoidance_witness 6 F hA
    have u := restrict_uniform hU sub
    have l := restrict_local hL sub
    obtain ⟨thin, thick⟩ := geom S u l hav
    refine finish (↑S : Set (Finset α)) u ?_ (fun _ hr _ hg ↦ pair_ge u l hav hr hg) ?_ thin thick
    · intro T ht
      obtain ⟨E, eS, d⟩ := hav T ht
      exact ⟨E,eS,d.symm⟩
    · intro R hr G hg T ht hs
      rw [inter_assoc] at hs ⊢
      exact small_triple u l hav hr hg ht hs
  · exact hC

/-- Exactly the externally audited finite geometric reduction used by the
current interface. It is a hypothesis of the final Lean theorem. -/
def StoneReduction (α : Type*) [DecidableEq α] : Prop :=
  ∀ S : Finset (Finset α),
    Uniform (↑S : Set (Finset α)) → Local (↑S : Set (Finset α)) →
    Avoids (↑S : Set (Finset α)) → StoneAfterMinimum (↑S : Set (Finset α))

/-- The unrestricted rank-31 upper bound with explicit external input.
There is no restriction on the size of the ground type or the family. -/
theorem rank31_upper (stone : StoneReduction α)
    {F : Set (Finset α)} (hU : Uniform F) (hL : Local F) :
    ∃ T : Finset α, T.card ≤ 6 ∧ Hits T F :=
  upper_of_finite_geometry (fun S u l a ↦
    let ext := stone_from_after_minimum u l a (stone S u l a)
    ⟨small_trace u l a ext, large_trace u l a ext⟩) hU hL

theorem rank31_upper_original (stone : StoneReduction α)
    {F : Set (Finset α)} (hU : Uniform F) (hL : FullLocal F) :
    ∃ T : Finset α, T.card ≤ 6 ∧ Hits T F :=
  rank31_upper stone hU (fullLocal_implies_local hL)

theorem rank31_witness (stone : StoneReduction α)
    {F : Set (Finset α)} (hU : Uniform F) (hA : Avoids F) :
    ∃ S : Finset (Finset α), (∀ E ∈ S, E ∈ F) ∧ S.Nonempty ∧
      S.card ≤ 7 ∧ (S.biUnion id).card ≤ 90 ∧ ∀ x, ∃ E ∈ S, x ∉ E :=
  small_witness_of_bound hA (rank31_upper stone hU)

end Rank31

#print axioms Rank31.upper_of_finite_geometry
#print axioms Rank31.small_triple
#print axioms Rank31.finite_avoidance_witness
#print axioms Rank31Lower.lower

#print axioms Rank31.rank31_upper_original
#print axioms Rank31.rank31_witness
#print axioms Rank31.rank31_lower_original
