import Witness

namespace F17.AuditCases

open Friedman17.Witness

def bar (n : ℕ) : Shape := ((List.range n).map fun i => ((i : ℤ), (0 : ℤ))).toFinset

/-- At length 17, the six- and seven-bars both pack exactly twice. The
positive-witness checker must reject this special boundary case. -/
theorem straight_seventeen_rejected : check (bar 17) (bar 6) 2 = false := by native_decide

/-- A false claim of three copies of the first target must be rejected. -/
theorem incorrect_count_rejected :
    check witness00.frame witness00.target 3 = false := by native_decide

/-- Geometric connectivity is a checked property, not an assumed input tag. -/
theorem disconnected_frame_rejected :
    check (insert ((50 : ℤ), (0 : ℤ)) (bar 12)) (bar 6) 2 = false := by native_decide

end F17.AuditCases
