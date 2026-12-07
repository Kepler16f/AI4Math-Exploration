import H19PureFinal107
import H19GraphFinal
import HepAll

namespace F17.H19AllExact
open Friedman17.HepWitness

/-- The four smallest distinguishing-frame areas, in catalogue order. -/
theorem four_exact_minima :
    IsMinimumArea w31.target 20 ∧ IsMinimumArea w86.target 18 ∧
    IsMinimumArea w107.target 20 ∧ IsMinimumArea wKaplan.target 18 :=
  ⟨H19GraphFinal.exact31, w86_exact_minimum, H19PureFinal107.exact107, wKaplan_exact_minimum⟩

#print axioms four_exact_minima
#print axioms F17.HepAll.all_heptominoes
end F17.H19AllExact
