import Std

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace FriedmanPaper
/-- Arithmetic over-approximation: all sorted width/height pairs below
the proposed minimum with area a multiple of the tile quota unit. -/
def candidates (quota ceiling maxShort : Nat) : List (Nat × Nat) :=
  ((List.range (maxShort+1)).flatMap fun w =>
    (List.range ceiling).filterMap fun h =>
      if 0 < w ∧ w ≤ h ∧ w*h < ceiling ∧ (w*h)%quota = 0 then some (w,h) else none)

theorem covers_every_smaller_dimension
    (q bound W w h : Nat)
    (hw : 0 < w) (hwh : w ≤ h)
    (squareCutoff : bound ≤ (W+1)*(W+1))
    (ha : w*h < bound) (hd : (w*h)%q = 0) :
    (w,h) ∈ candidates q bound W := by
  have hw' : w < W+1 := by
    by_cases test : w < W+1
    · exact test
    · have lo : W+1 ≤ w := by omega
      have loh : W+1 ≤ h := by omega
      have hlo : (W+1)*(W+1) ≤ w*h := Nat.mul_le_mul lo loh
      omega
  have hle : h ≤ w*h := by
    have q := Nat.mul_le_mul_right h (show 1 ≤ w by omega)
    simpa using q
  have hh : h < bound := by omega
  unfold candidates
  apply List.mem_flatMap.mpr
  refine ⟨w, List.mem_range.mpr hw', ?_⟩
  apply List.mem_filterMap.mpr
  exact ⟨h, List.mem_range.mpr hh, by simp [hw,hwh,ha,hd]⟩

theorem L4_small_count : (candidates 8 144 11).length = 75 := by decide
theorem L5_small_count : (candidates 10 280 16).length = 145 := by decide

theorem L4_complete_arithmetic (w h : Nat) (hw : 0 < w)
    (wh : w ≤ h) (hl : w*h < 144) (hd : (w*h)%8 = 0) :
    (w,h) ∈ candidates 8 144 11 :=
  covers_every_smaller_dimension 8 144 11 w h hw wh (by decide) hl hd

theorem L5_complete_arithmetic (w h : Nat) (hw : 0 < w)
    (wh : w ≤ h) (hl : w*h < 280) (hd : (w*h)%10 = 0) :
    (w,h) ∈ candidates 10 280 16 :=
  covers_every_smaller_dimension 10 280 16 w h hw wh (by decide) hl hd

#print axioms L4_small_count
#print axioms L5_small_count
#print axioms L4_complete_arithmetic
#print axioms L5_complete_arithmetic
end FriedmanPaper
