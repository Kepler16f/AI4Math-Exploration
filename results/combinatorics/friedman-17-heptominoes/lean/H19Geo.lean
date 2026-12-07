import H19Probe
import HepWitnessExtra

/-!
The area-19 branch for t7-107 needs only three specified rival shapes.
This module proves the geometric soundness of that restricted test, as well
as a reusable interface for an exhaustive enumeration of candidate frames.
-/
namespace F17.H19Geo

open Friedman17.Witness Friedman17.HepWitness H19Probe H19Parity

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Six-cell bent Y. -/
def bentY : Shape := fromPoints [(0,0),(0,1),(1,1),(1,2),(2,1),(3,1)]
/-- Straight pentomino. -/
def straight5 : Shape := fromPoints [(0,0),(0,1),(0,2),(0,3),(0,4)]
/-- Skew tetromino. -/
def skew4 : Shape := fromPoints [(0,0),(0,1),(1,1),(1,2)]

theorem bentY_info : Connected bentY ∧ bentY.card = 6 ∧ (0,0) ∈ bentY :=
  ⟨connectedCheck_sound (by decide),by decide,by decide⟩
theorem straight5_info : Connected straight5 ∧ straight5.card = 5 ∧ (0,0) ∈ straight5 :=
  ⟨connectedCheck_sound (by decide),by decide,by decide⟩
theorem skew4_info : Connected skew4 ∧ skew4.card = 4 ∧ (0,0) ∈ skew4 :=
  ⟨connectedCheck_sound (by decide),by decide,by decide⟩

def t107Candidate (F : Shape) : Bool :=
  fastAtLeast F w107.target (1,1) 2 &&
  fastAtLeast F q107 (1,1) 3 &&
  fastAtLeast F r107 (1,1) 3

def exactTwo (F Q : Shape) : Bool :=
  fastAtLeast F Q (0,0) 2 && !fastAtLeast F Q (0,0) 3

def t107Blocker (F : Shape) : Bool :=
  exactTwo F bentY || exactTwo F straight5 || exactTwo F skew4

def t107Reject (F : Shape) : Bool :=
  !t107Candidate F || t107Blocker F

theorem t107Candidate_of_distinguishing {F : Shape} {k : ℕ}
    (h : Distinguishing F w107.target k) (hk : 0 < k) (hf : F.card ≤ 19) :
    t107Candidate F = true := by
  have hk₂ := count_two_of_area_le_nineteen h hk w107_heptomino hf
  subst k
  have hq := donor_has_three h hk w107_heptomino
    (show q107 ⊆ w107.target by exact Finset.erase_subset _ _)
    (connectedCheck_sound (F := q107) (by decide)) (by decide)
  have hr := donor_has_three h hk w107_heptomino
    (show r107 ⊆ w107.target by exact Finset.erase_subset _ _)
    (connectedCheck_sound (F := r107) (by decide)) (by decide)
  unfold t107Candidate
  rw [(fastAtLeast_iff (P := w107.target) (p0 := (1,1)) (by decide)).mpr h.2.2.1.1,
      (fastAtLeast_iff (P := q107) (p0 := (1,1)) (by decide)).mpr hq,
      (fastAtLeast_iff (P := r107) (p0 := (1,1)) (by decide)).mpr hr]
  rfl

theorem t107Blocked_of_test {F : Shape} {k : ℕ}
    (h : Distinguishing F w107.target k) (hk : 0 < k) (hf : F.card ≤ 19)
    (hBlock : t107Blocker F = true) : False := by
  have hk₂ := count_two_of_area_le_nineteen h hk w107_heptomino hf
  subst k
  have aux {Q : Shape} (hQ : Connected Q) (hc : Q.card ≠ 7) (ha : (0,0) ∈ Q)
      (hExact : exactTwo F Q = true) : False := by
    have he : ExactPack F Q 2 := (exactFast_iff ha).mp hExact
    have eq := congruent_card (h.2.2.2 Q hQ he)
    rw [w107_heptomino] at eq
    exact hc eq.symm
  simp only [t107Blocker,Bool.or_eq_true] at hBlock
  rcases hBlock with (e|e)|e
  · exact aux bentY_info.1 (by decide) bentY_info.2.2 e
  · exact aux straight5_info.1 (by decide) straight5_info.2.2 e
  · exact aux skew4_info.1 (by decide) skew4_info.2.2 e

/-- A true result is a certificate excluding this frame at area at most 19. -/
theorem t107Reject_sound {F : Shape} {k : ℕ} (hr : t107Reject F = true)
    (h : Distinguishing F w107.target k) (hk : 0 < k) (hf : F.card ≤ 19) : False := by
  have hc := t107Candidate_of_distinguishing h hk hf
  have hb : t107Blocker F = true := by simpa [t107Reject,hc] using hr
  exact t107Blocked_of_test h hk hf hb

/-- The precise interface that a finite area-19 search needs to discharge. -/
theorem t107_exact_minimum_of_candidate_check
    (h19 : ∀ F : Shape, Connected F → F.card = 19 →
      AtLeast F r107 3 → t107Reject F = true) :
    IsMinimumArea w107.target 20 := by
  refine ⟨⟨w107_20.frame,2,w107_20_verified.1,by decide,w107_20_verified.2⟩,?_⟩
  intro F k hk h
  by_contra! hlt
  have hlow := t7_107_ge_nineteen h hk
  have hD := donor_has_three h hk w107_heptomino
    (show r107 ⊆ w107.target by exact Finset.erase_subset _ _)
    (connectedCheck_sound (F := r107) (by decide)) (by decide)
  exact t107Reject_sound (h19 F h.1 (by omega) hD) h hk (by omega)

#print axioms t107Reject_sound
#print axioms t107_exact_minimum_of_candidate_check


end F17.H19Geo
