import Rank31
import Mathlib.Data.Finset.Powerset

namespace Rank31
open Finset
variable {α : Type*} [DecidableEq α]

/-- Canonical vertex-budget formulation: any subfamily supported on a
set of at most 90 vertices has a common point if nonempty. -/
def GroundLocal (F : Set (Finset α)) : Prop :=
  ∀ U : Finset α, U.card ≤ 90 → ∀ H : Set (Finset α), H ⊆ F →
    H.Nonempty → (∀ E ∈ H, E ⊆ U) → ∃ x, ∀ E ∈ H, x ∈ E

theorem groundLocal_iff_fullLocal {F : Set (Finset α)} :
    GroundLocal F ↔ FullLocal F := by
  classical
  constructor
  · intro hg S sf sn hu
    exact hg (S.biUnion id) hu (↑S : Set (Finset α)) (fun _ he ↦ sf _ he)
      (by simpa using sn) (fun E he x hx ↦ mem_biUnion.mpr ⟨E,he,hx⟩)
  · intro hf U hu H hfam hnon hU
    let S := U.powerset.filter (fun E ↦ E ∈ H)
    have mem (E : Finset α) : E ∈ S ↔ E ∈ H := by
      exact ⟨fun he ↦ (mem_filter.mp he).2,
        fun he ↦ mem_filter.mpr ⟨mem_powerset.mpr (hU E he),he⟩⟩
    have sF : ∀ E ∈ S, E ∈ F := fun E he ↦ hfam ((mem E).mp he)
    have sN : S.Nonempty := by
      obtain ⟨E,he⟩ := hnon
      exact ⟨E,(mem E).mpr he⟩
    have sU : S.biUnion id ⊆ U := by
      intro x hx
      obtain ⟨E,he,xe⟩ := mem_biUnion.mp hx
      exact hU E ((mem E).mp he) xe
    obtain ⟨x,hx⟩ := hf S sF sN ((card_le_card sU).trans hu)
    exact ⟨x,fun E he ↦ hx E ((mem E).mpr he)⟩

theorem rank31_ground_upper (stone : StoneReduction α)
    {F : Set (Finset α)} (hU : Uniform F) (hL : GroundLocal F) :
    ∃ T : Finset α, T.card ≤ 6 ∧ Hits T F :=
  rank31_upper_original stone hU (groundLocal_iff_fullLocal.mp hL)

theorem rank31_ground_lower :
    Uniform eht31 ∧ GroundLocal eht31 ∧
    (∃ T, T.card = 6 ∧ Hits T eht31) ∧ (∀ T, T.card ≤ 5 → ¬ Hits T eht31) := by
  obtain ⟨u,l,h₁,h₂⟩ := rank31_lower_original
  exact ⟨u,groundLocal_iff_fullLocal.mpr l,h₁,h₂⟩

end Rank31

#print axioms Rank31.groundLocal_iff_fullLocal
#print axioms Rank31.rank31_ground_upper
#print axioms Rank31.rank31_ground_lower
