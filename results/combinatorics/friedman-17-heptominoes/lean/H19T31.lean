import HepWitnessExtra
import H19Probe

namespace F17.H19T31
open Friedman17.Witness Friedman17.HepWitness H19Parity H19Probe

def third31 := w31.target.erase (1,3)

def blockers31 (F : Shape) : Bool :=
  !fastAtLeast F q31 (0,1) 3 || !fastAtLeast F third31 (0,0) 3

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem blockers31_sound {F : Shape} {k : ℕ}
    (hb : blockers31 F = true) (h : Distinguishing F w31.target k)
    (hk : 0 < k) : False := by
  have hq := donor_has_three h hk w31_heptomino
    (show q31 ⊆ w31.target by exact Finset.erase_subset _ _)
    (connectedCheck_sound (F := q31) (by decide)) (by decide)
  have hr := donor_has_three h hk w31_heptomino
    (show third31 ⊆ w31.target by exact Finset.erase_subset _ _)
    (connectedCheck_sound (F := third31) (by decide)) (by decide)
  unfold blockers31 at hb
  rw [(fastAtLeast_iff (P := q31) (p0 := (0,1)) (by decide)).mpr hq,
    (fastAtLeast_iff (P := third31) (p0 := (0,0)) (by decide)).mpr hr] at hb
  contradiction

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem t31_exact_minimum_of_candidate_check
    (h19 : ∀ F : Shape, Connected F → F.card = 19 →
      AtLeast F r31 3 → blockers31 F = true) : IsMinimumArea w31.target 20 := by
  refine ⟨⟨w31_20.frame,2,w31_20_verified.1,by decide,w31_20_verified.2⟩,?_⟩
  intro F k hk h
  by_contra! hlt
  have hlow := t7_31_ge_nineteen h hk
  have hpack := donor_has_three h hk w31_heptomino
    (show r31 ⊆ w31.target by exact Finset.erase_subset _ _)
    (connectedCheck_sound (F := r31) (by decide)) (by decide)
  exact blockers31_sound (h19 F h.1 (by omega) hpack) h hk

#print axioms blockers31_sound
#print axioms t31_exact_minimum_of_candidate_check
end F17.H19T31
