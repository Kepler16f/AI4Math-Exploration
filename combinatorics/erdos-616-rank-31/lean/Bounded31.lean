import Compact31

namespace Rank31
open Finset
variable {α : Type*} [DecidableEq α]

/-- The original rank-31 local condition, with no bound on the number
of members of the subfamily. The union bound makes any such subfamily
finite: its members range through subsets of a finite set. -/
def FullLocal (F : Set (Finset α)) : Prop :=
  ∀ S : Finset (Finset α), (∀ E ∈ S, E ∈ F) → S.Nonempty →
    (S.biUnion id).card ≤ 90 → ∃ x, ∀ E ∈ S, x ∈ E

theorem fullLocal_implies_local {F : Set (Finset α)} (h : FullLocal F) : Local F :=
  fun S sF hn _ hcard ↦ h S sF hn hcard

/-- State the strengthened conclusion in terms of a witness subfamily. -/
theorem small_witness_of_bound {F : Set (Finset α)} (hA : Avoids F)
    (hupper : Local F → ∃ T : Finset α, T.card ≤ 6 ∧ Hits T F) :
    ∃ S : Finset (Finset α), (∀ E ∈ S, E ∈ F) ∧ S.Nonempty ∧
      S.card ≤ 7 ∧ (S.biUnion id).card ≤ 90 ∧ ∀ x, ∃ E ∈ S, x ∉ E := by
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

end Rank31
