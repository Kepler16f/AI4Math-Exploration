import Rank36Critical
import Mathlib.Data.Finset.Powerset

namespace Rank36
open Finset
variable {α : Type*} [DecidableEq α]

def FullLocal (F : Set (Finset α)) : Prop :=
  ∀ S : Finset (Finset α), (∀ E ∈ S, E ∈ F) → S.Nonempty →
    (S.biUnion id).card ≤ 105 → ∃ x, ∀ E ∈ S, x ∈ E

def GroundLocal (F : Set (Finset α)) : Prop :=
  ∀ U : Finset α, U.card ≤ 105 → ∀ H : Set (Finset α), H ⊆ F →
    H.Nonempty → (∀ E ∈ H, E ⊆ U) → ∃ x, ∀ E ∈ H, x ∈ E

theorem fullLocal_implies_local {F : Set (Finset α)} (h : FullLocal F) : Local F :=
  fun S sF hn _ hcard ↦ h S sF hn hcard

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

/-- An exact witness version of the strengthened upper bound. -/
theorem witness_of_upper {F : Set (Finset α)} (hA : Avoids F)
    (hupper : Local F → ∃ T : Finset α, T.card ≤ 7 ∧ Hits T F) :
    ∃ S : Finset (Finset α), (∀ E ∈ S, E ∈ F) ∧ S.Nonempty ∧
      S.card ≤ 7 ∧ (S.biUnion id).card ≤ 105 ∧ ∀ x, ∃ E ∈ S, x ∉ E := by
  classical
  have hn : ¬ Local F := by
    intro hloc
    obtain ⟨T,hT,hit⟩ := hupper hloc
    obtain ⟨E,eF,hd⟩ := hA T hT
    obtain ⟨x,hx⟩ := hit E eF
    exact disjoint_left.mp hd (mem_inter.mp hx).2 (mem_inter.mp hx).1
  unfold Local at hn
  push Not at hn
  exact hn

end Rank36
