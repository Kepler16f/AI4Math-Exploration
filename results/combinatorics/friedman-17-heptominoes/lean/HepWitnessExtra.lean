import HepWitness

/-! Independently checked improvements. The generic area lower bound proves
that the new area-18 holed frame attains the exact minimum. The other two
finite checks certify upper bounds; negative C++ runs are not Lean theorems. -/

namespace Friedman17.HepWitness

open Friedman17.Witness

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def w31_21 : Record := ⟨w31.target, fromPoints [(0,4), (1,3), (1,4), (1,5), (1,6), (2,1), (2,3), (3,0), (3,1), (3,2), (3,3), (3,4), (4,0), (4,4), (5,0), (5,4), (5,5), (5,6), (5,7), (6,0), (6,5)], 2, 21⟩

theorem w31_21_verified : Verified w31_21 := by
  change w31_21.frame.card = 21 ∧ Distinguishing w31_21.frame w31.target 2
  exact ⟨by decide, check_sound (by native_decide)⟩

def w107_20 : Record := ⟨w107.target, fromPoints [(0,4), (1,1), (1,4), (1,7), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (3,0), (3,1), (3,2), (3,4), (3,7), (4,1), (4,7)], 2, 20⟩

theorem w107_20_verified : Verified w107_20 := by
  change w107_20.frame.card = 20 ∧ Distinguishing w107_20.frame w107.target 2
  exact ⟨by decide, check_sound (by native_decide)⟩

def wKaplan18 : Record := ⟨wKaplan.target, fromPoints [(0,0), (0,1), (0,2), (0,3), (0,4), (1,0), (1,2), (1,4), (2,0), (2,1), (2,2), (2,4), (2,5), (3,3), (3,5), (4,3), (4,4), (4,5)], 2, 18⟩

theorem wKaplan18_verified : Verified wKaplan18 := by
  change wKaplan18.frame.card = 18 ∧ Distinguishing wKaplan18.frame wKaplan.target 2
  exact ⟨by decide, check_sound (by native_decide)⟩


def w31_20 : Record := ⟨w31.target, fromPoints [(0,0), (0,1), (0,2), (1,2), (1,3), (1,4), (1,5), (1,6), (2,2), (2,6), (2,7), (3,2), (3,6), (4,4), (4,5), (4,6), (5,3), (5,4), (6,4), (7,4)], 2, 20⟩

theorem w31_20_verified : Verified w31_20 := by
  change w31_20.frame.card = 20 ∧ Distinguishing w31_20.frame w31.target 2
  exact ⟨by decide, check_sound (by native_decide)⟩

theorem wKaplan_exact_minimum : IsMinimumArea wKaplan.target 18 := by
  refine ⟨⟨wKaplan18.frame, 2, wKaplan18_verified.1, by decide, wKaplan18_verified.2⟩, ?_⟩
  intro F k hk h
  exact heptomino_area_ge_eighteen h hk wKaplan_heptomino

#print axioms wKaplan_exact_minimum
#print axioms w31_20_verified
#print axioms w31_21_verified
#print axioms w107_20_verified

end Friedman17.HepWitness
