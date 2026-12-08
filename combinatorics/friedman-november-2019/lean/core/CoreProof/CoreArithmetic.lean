import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

namespace Friedman2019

/-- Euler + face-walk counting for the simple plane core. Here (T=w+h);
the two premises are geometrical, not supplied by this arithmetic theorem. -/
theorem simple_core_from_face_count {n e t f : ℤ}
    (hEuler : f = e - n + 1)
    (hFaceCount : 2*e ≤ (2*t-4) + 4*f) : 2*n-t ≤ e := by omega

/-- Primitive digon counting. The m=1 case uses actual paths exiting through
each endpoint after the other endpoint is removed. -/
theorem primitive_digon_from_face_count {m e f : ℕ}
    (hEuler : f + m = e + 1)
    (hFaceCount : 2*e+2 ≤ 4*f)
    (hSingleton : m = 1 → 2 ≤ e) : 3*m ≤ 2*e := by
  by_cases hm : m = 1
  · have := hSingleton hm
    omega
  · omega

/-- Abstract arithmetic certificate for a recursively collapsed digon.
Construction of such trees from actual plane embeddings is not encoded. -/
inductive DigonBudget : ℕ → ℕ → Prop
  | primitive {m e f : ℕ} :
      f + m = e + 1 → 2*e+2 ≤ 4*f → (m = 1 → 2 ≤ e) → DigonBudget m e
  | split {m₁ m₂ e₁ e₂ : ℕ} :
      DigonBudget m₁ e₁ → DigonBudget m₂ e₂ → DigonBudget (m₁+m₂) (e₁+e₂)

theorem DigonBudget.contact_bound {m e : ℕ} (h : DigonBudget m e) :
    3*m ≤ 2*e := by
  induction h with
  | primitive hEuler hFaceCount hSingleton =>
    exact primitive_digon_from_face_count hEuler hFaceCount hSingleton
  | split _ _ h₁ h₂ => omega

/-- The actual strengthened estimate, retaining the boundary coefficient
before replacing it by 1. All plane/contact hypotheses are explicit. -/
theorem contact_core_bound_sharp {n n₀ e e₀ t M : ℚ} (hM : 0 ≤ M)
    (hCore : 2*n₀-t ≤ e₀)
    (hBudget : n-n₀ ≤ M*e₀)
    (hDigon : e₀ + (3/2)*(n-n₀) ≤ e) :
    (3/2 + 1/(2*(1+2*M)))*n -
      (3/4 + 1/(4*(1+2*M)))*t ≤ e := by
  have hpos : 0 < 1 + 2*M := by linarith
  have hmult : 2*n-t ≤ e₀*(1+2*M) := by linarith only [hCore,hBudget]
  have hlo : (2*n-t)/(1+2*M) ≤ e₀ := (div_le_iff₀ hpos).2 hmult
  calc
    (3/2 + 1/(2*(1+2*M)))*n - (3/4 + 1/(4*(1+2*M)))*t
        = 3*n/2 + ((2*n-t)/(1+2*M))/4 - 3*t/4 := by
          field_simp [ne_of_gt hpos]
          <;> ring
    _ ≤ e := by linarith only [hlo,hCore,hDigon]

/-- The constant published in the handwritten proof. -/
theorem contact_core_bound {n n₀ e e₀ t M : ℚ} (hM : 0 ≤ M) (ht : 0 ≤ t)
    (hCore : 2*n₀-t ≤ e₀)
    (hBudget : n-n₀ ≤ M*e₀)
    (hDigon : e₀ + (3/2)*(n-n₀) ≤ e) :
    ((3 + 1/(1+2*M))/2)*n-t ≤ e := by
  have hpos : 0 < 1 + 2*M := by linarith
  have hcoef : (3/4 + 1/(4*(1+2*M)) : ℚ) ≤ 1 := by
    have hdiv : (1/(4*(1+2*M)) : ℚ) ≤ 1/4 := by
      apply (div_le_iff₀ (by linarith : 0 < (4*(1+2*M) : ℚ))).2
      linarith
    linarith
  have hcoeft := mul_le_mul_of_nonneg_right hcoef ht
  have heq : ((3+1/(1+2*M))/2 : ℚ) = 3/2 + 1/(2*(1+2*M)) := by
    field_simp [ne_of_gt hpos]
    <;> ring
  rw [heq]
  linarith only [hcoeft, contact_core_bound_sharp hM hCore hBudget hDigon]

/-- From equal-frequency degrees (2E=mu N), a core bound and the
tile area identity, the shorter integral side has the stated cutoff. -/
theorem short_side_cutoff {n e a γ μ : ℚ} {w h : ℕ}
    (ha : 0 < a) (hγ : μ < γ) (hh : 0 < h) (hwh : w ≤ h)
    (hBalanced : 2*e = μ*n)
    (hArea : a*n = (w:ℚ)*(h:ℚ))
    (hContact : (γ/2)*n - ((w:ℚ)+(h:ℚ)) ≤ e) :
    w ≤ ⌊4*a/(γ-μ)⌋₊ := by
  have hd : 0 < γ-μ := sub_pos.mpr hγ
  have hrat : 0 ≤ 4*a/(γ-μ) := div_nonneg (by linarith) hd.le
  have hq : (γ-μ)*n ≤ 2*((w:ℚ)+(h:ℚ)) := by
    linarith only [hBalanced,hContact]
  have h₁ := mul_le_mul_of_nonneg_left hq ha.le
  have hwh' : (w:ℚ) ≤ (h:ℚ) := by exact_mod_cast hwh
  have hh' : 0 < (h:ℚ) := by exact_mod_cast hh
  have h₂ : (w:ℚ)+(h:ℚ) ≤ 2*(h:ℚ) := by linarith
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2*a by linarith)
  have h₄ : ((w:ℚ)*(γ-μ))*(h:ℚ) ≤ (4*a)*(h:ℚ) := by
    calc
      ((w:ℚ)*(γ-μ))*(h:ℚ)
          = a*((γ-μ)*n) := by
            calc
              _ = (γ-μ)*((w:ℚ)*(h:ℚ)) := by ring
              _ = _ := by rw [← hArea]; ring
      _ ≤ a*(2*((w:ℚ)+(h:ℚ))) := h₁
      _ = (2*a)*((w:ℚ)+(h:ℚ)) := by ring
      _ ≤ (2*a)*(2*(h:ℚ)) := h₃
      _ = (4*a)*(h:ℚ) := by ring
  exact (Nat.le_floor_iff hrat).2 ((le_div_iff₀ hd).2 ((mul_le_mul_right hh').1 h₄))

/-- The universal theorem's explicit sufficient case (mu≤3), conditional
on the geometric core/digon decomposition and on the elementary counts. -/
theorem mean_at_most_three_cutoff {n n₀ e e₀ a M μ : ℚ} {w h : ℕ}
    (ha : 0 < a) (hM : 0 ≤ M) (hμ : μ ≤ 3) (hh : 0 < h) (hwh : w ≤ h)
    (hBalanced : 2*e = μ*n)
    (hArea : a*n = (w:ℚ)*(h:ℚ))
    (hCore : 2*n₀-((w:ℚ)+(h:ℚ)) ≤ e₀)
    (hBudget : n-n₀ ≤ M*e₀)
    (hDigon : e₀ + (3/2)*(n-n₀) ≤ e) :
    w ≤ ⌊4*a/(3 + 1/(1+2*M) - μ)⌋₊ := by
  have hpos : 0 < 1 + 2*M := by linarith
  have hfrac : 0 < (1/(1+2*M) : ℚ) := div_pos (by norm_num) hpos
  have hγ : μ < 3 + 1/(1+2*M) := by linarith
  have ht : 0 ≤ (w:ℚ)+(h:ℚ) := add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact short_side_cutoff ha hγ hh hwh hBalanced hArea
    (contact_core_bound hM ht hCore hBudget hDigon)

#print axioms simple_core_from_face_count
#print axioms DigonBudget.contact_bound
#print axioms contact_core_bound_sharp
#print axioms mean_at_most_three_cutoff

end Friedman2019
