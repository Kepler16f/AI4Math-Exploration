import Rank36
import Rank36Gap

/-!
# From the replayed finite traces to the general optimum

The remaining obligation is the sound output of the C++ traces.
Lean does not run a foreign checker, accept its booleans unchecked,
or assert these finite results as axioms.
-/
namespace Rank36
open Finset
variable {α : Type*} [DecidableEq α]

/-- The five explicit forbidden companion types. No analytic lemma is
part of the external interface: the (7,7) closure is internal to Lean. -/
def BareChecks (α : Type*) [DecidableEq α] : Prop :=
  ∀ S : Finset (Finset α), Uniform (↑S : Set (Finset α)) →
    Local (↑S : Set (Finset α)) → Avoids (↑S : Set (Finset α)) → Critical S →
    (∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A ∩ B).card ≤ 14) →
    SearchedTypes (↑S : Set (Finset α))

theorem replay_of_bare (b : BareChecks α) : ReplayAndClosure α := by
  intro S u l av crit cap
  have all : SearchedTypes (↑S : Set (Finset α)) := b S u l av crit cap
  exact ⟨all,closure77 u l av (spread_seven u l av) all.early⟩

theorem t36_eq_seven_of_bare_checks (checks : ∀ (α : Type) [DecidableEq α], BareChecks α) :
    t36 = 7 :=
  t36_eq_seven (fun α _ ↦ replay_of_bare (checks α))

end Rank36

#print axioms Rank36.t36_eq_seven_of_bare_checks
