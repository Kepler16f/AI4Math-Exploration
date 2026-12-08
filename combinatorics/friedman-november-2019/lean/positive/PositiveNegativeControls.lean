import PositiveWitnesses

namespace Friedman2019.NegativeControls

open MathMagicLiteral

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem diagonal_not_adjacent : ¬ UnitAdj (0,0) (1,1) := by
  unfold UnitAdj
  decide

theorem side_is_adjacent : UnitAdj (0,0) (0,1) := by
  unfold UnitAdj
  decide

/-- These two dominoes meet along two edges, but count as one contact. -/
def dominoPair : Literal :=
  ⟨2,2,[(0,0),(0,1)],[[(0,0),(0,1)],[(1,0),(1,1)]],2^7+2^21⟩

theorem domino_checked : Realizes dominoPair [1] 2 := by
  unfold Realizes
  decide

theorem two_unit_edges_not_two_neighbors :
    ¬ HasDegree dominoPair.board 0 2 := by
  intro h
  have h1 : HasDegree dominoPair.board 0 1 :=
    checked_degree dominoPair [1] 2 domino_checked 0 (by decide)
  have bad := degree_unique dominoPair.board 0 1 2 h1 h
  omega

theorem shifted_copy_rejected :
    motionCheck L4_45.witness (⟨false,false,false,1,0⟩ :: L4_45.moves.tail) = false := by decide

theorem corrupt_ownership_rejected :
    ({ L4_45.witness with code := L4_45.witness.code + 1 } : Literal).cellCheck = false := by decide

theorem wrong_multiplicity_rejected :
    ¬ Realizes L5_45.witness [4,5] 27 := by
  intro h
  have h' : [4,5].all (fun d => L5_45.witness.degrees.count d == 27) = false := by decide
  have := h.2.2.2.2.2.2
  rw [h'] at this
  contradiction

#print axioms diagonal_not_adjacent
#print axioms two_unit_edges_not_two_neighbors
#print axioms shifted_copy_rejected
#print axioms corrupt_ownership_rejected
#print axioms wrong_multiplicity_rejected

end Friedman2019.NegativeControls
