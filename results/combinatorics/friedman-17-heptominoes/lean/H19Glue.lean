import HepWitnessExtra
import H19Scan
import H19EnumScan
import H19Geo
import H19Transport

namespace F17.H19Glue

open Friedman17.Witness Friedman17.HepWitness
open H19Parity H19Probe

theorem candidate_in_executable {F D : Shape} (hD : D.card = 6) (hF : Connected F)
    (ha : F.card = 19) (hp : AtLeast F D 3) :
    ∃ G ∈ H19Scan.frames19 D, Congruent F G :=
  H19EnumScan.scanned_candidate_of_three_donors hD hF ha hp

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
theorem t31_minimum_from_scan
    (hscan : (H19Scan.frames19 r31).all blockers31 = true) :
    IsMinimumArea w31.target 20 := by
  refine ⟨⟨w31_20.frame,2,w31_20_verified.1,by decide,w31_20_verified.2⟩,?_⟩
  intro F k hk h
  by_contra! hlt
  have hlow := t7_31_ge_nineteen h hk
  have hpack := donor_has_three h hk w31_heptomino
    (show r31 ⊆ w31.target by exact Finset.erase_subset _ _)
    (connectedCheck_sound (F := r31) (by decide)) (by decide)
  obtain ⟨G,hG,hFG⟩ := candidate_in_executable (D := r31) (by decide) h.1 (by omega) hpack
  exact blockers31_sound (List.all_eq_true.mp hscan G hG)
    (H19Transport.distinguishing_frame_congruent hFG h) hk

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem t107_minimum_from_scan
    (hscan : (H19Scan.frames19 r107).all H19Geo.t107Reject = true) :
    IsMinimumArea w107.target 20 := by
  refine ⟨⟨w107_20.frame,2,w107_20_verified.1,by decide,w107_20_verified.2⟩,?_⟩
  intro F k hk h
  by_contra! hlt
  have hlow := t7_107_ge_nineteen h hk
  have hpack := donor_has_three h hk w107_heptomino
    (show r107 ⊆ w107.target by exact Finset.erase_subset _ _)
    (connectedCheck_sound (F := r107) (by decide)) (by decide)
  obtain ⟨G,hG,hFG⟩ := candidate_in_executable (D := r107) (by decide) h.1 (by omega) hpack
  have hk' : G.card ≤ 19 := (congruent_card hFG).symm.trans_le (by omega)
  exact H19Geo.t107Reject_sound (List.all_eq_true.mp hscan G hG)
    (H19Transport.distinguishing_frame_congruent hFG h) hk hk'

#print axioms t31_minimum_from_scan
#print axioms t107_minimum_from_scan
end F17.H19Glue
