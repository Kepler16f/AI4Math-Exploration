import Rank31
import Sharp

namespace Rank31

/-- Exact trade-off: no increase in one budget compensates for decreasing
the other. Only the sufficiency direction needs Stone's external input. -/
theorem thresholds (h : ∀ (α : Type) [DecidableEq α], StoneReduction α)
    (a b : ℕ) : Rank31Sharp.Valid a b ↔ 7 ≤ a ∧ 90 ≤ b := by
  apply Rank31Sharp.parameter_iff
  intro α inst F hu hl
  exact rank31_upper (h α) hu hl

end Rank31

#print axioms Rank31.thresholds
