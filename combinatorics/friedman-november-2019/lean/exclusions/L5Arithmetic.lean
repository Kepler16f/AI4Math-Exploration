import Std.Tactic
namespace L5Audit

/-- Each input coordinate of a halo-generating placement is bounded
by this compositional arithmetic. Geometric hypotheses are explicit. -/
theorem corner_padding {k anchor chosen halo candidate : Nat}
    (ha : anchor < k) (ht : chosen ≤ anchor+3)
    (hh : halo ≤ chosen+1) (hf : candidate ≤ halo+3) :
    candidate < k+7 := by omega

theorem halo_padding {k anchor chosen halo : Nat}
    (ha : anchor < k) (ht : chosen ≤ anchor+3) (hh : halo ≤ chosen+1) :
    halo < k+4 := by omega

def depth (w : Nat) : Nat :=
  if w=25 then 16
  else if w ≤ 7 ∨ w=9 ∨ w=11 ∨ w=13 then 6
  else 10

def residuals : List (Nat × Nat) :=
  [(4,10),(5,8),(5,10),(5,12),(6,10),(7,10),(8,10),(8,15),
   (9,10),(10,10),(10,11),(10,12),(10,13),(10,14),(10,15),(10,16),
   (12,15),(14,15),(15,16)]

theorem residuals_length : residuals.length = 19 := by decide

set_option maxHeartbeats 0 in
theorem finite_residual_check :
    ∀ (w : Fin 26) (h : Fin 23),
      1 ≤ w.val → w.val ≤ h.val → h.val < depth w.val+7 →
      10 ∣ w.val*h.val → 30 < w.val*h.val →
      (w.val,h.val) ∈ residuals := by decide

theorem residual_member {w h : Nat}
    (hw0 : 1 ≤ w) (hw : w ≤ 25) (hwh : w ≤ h) (hh : h < depth w+7)
    (hd : 10 ∣ w*h) (ha : 30 < w*h) :
    (w,h) ∈ residuals := by
  have ht : depth w ≤ 16 := by
    by_cases hp : w=25
    · simp [depth,hp]
    · by_cases hq : w ≤ 7 ∨ w=9 ∨ w=11 ∨ w=13 <;> simp [depth,hp,hq]
  exact finite_residual_check ⟨w,by omega⟩ ⟨h,by omega⟩ hw0 hwh hh hd ha

/-- This theorem is only the arithmetic reduction, not geometry or a
Lean formalization of the external C++ zero-search certificates. -/
theorem l5_board_partition {w h : Nat}
    (hw0 : 1 ≤ w) (hwh : w ≤ h) (hd : 10 ∣ w*h) (ha : 30 < w*h) :
    26 ≤ w ∨ (w ≤ 25 ∧ depth w+7 ≤ h) ∨ (w,h) ∈ residuals := by
  by_cases hw : 26 ≤ w
  · exact Or.inl hw
  right
  by_cases hh : depth w+7 ≤ h
  · exact Or.inl ⟨by omega, hh⟩
  · exact Or.inr (residual_member hw0 (by omega) hwh (by omega) hd ha)

#print axioms L5Audit.finite_residual_check
#print axioms L5Audit.l5_board_partition

end L5Audit
