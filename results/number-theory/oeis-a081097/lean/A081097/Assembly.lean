import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Lean.Elab.Tactic.Omega

namespace A081097.Assembly

/-! Structural bridge from the exact ordered Pell shift to recurrences.
These lemmas have no hypotheses about numerical approximation of floors. -/

/-- The two coordinates of a solution in the quadratic order. -/
abbrev XY := ℤ × ℤ

/-- Multiplication by the pair `(u,v)` in the order with radicand `m`. -/
def step (m u v : ℤ) (p : XY) : XY :=
  (u * p.1 + m * v * p.2, v * p.1 + u * p.2)

theorem trace_step {m u v : ℤ} (hunit : u ^ 2 - m * v ^ 2 = 1) (p : XY) :
    (step m u v (step m u v p)).1 =
      2 * u * (step m u v p).1 - p.1 := by
  rcases p with ⟨x,y⟩
  simp only [step]
  linear_combination -x * hunit

/-- If one step shifts an ordered enumeration by `r`, the literal integer
coordinates satisfy a fixed affine recurrence at every legal index. -/
theorem affine_of_ordered_shift {m u v : ℤ} (hm : m ≠ 0)
    (hunit : u ^ 2 - m * v ^ 2 = 1) {r : ℕ}
    (P : ℕ → XY) (a : ℕ → ℤ)
    (hshift : ∀ j, P (j + r) = step m u v (P j))
    (hx : ∀ j, (P j).1 = m * a j - 1)
    (b : ℤ) (hb : m * b = 2 - 2 * u) :
    ∀ j, a (j + r + r) = 2 * u * a (j + r) - a j + b := by
  intro j
  have h := trace_step hunit (P j)
  rw [← hshift j, ← hshift (j + r), hx, hx, hx] at h
  apply mul_left_cancel₀ hm
  calc
    m * a (j + r + r) = 2 * u * (m * a (j + r)) - m * a j + (2 - 2*u) := by
      linarith only [h]
    _ = m * (2 * u * a (j + r) - a j + b) := by
      rw [← hb]
      ring

/-- The congruence on the unit supplies an integral affine constant. -/
theorem integral_affine_of_ordered_shift {m u v : ℤ} (hm : m ≠ 0)
    (hunit : u ^ 2 - m * v ^ 2 = 1) (hu : m ∣ u - 1) {r : ℕ}
    (P : ℕ → XY) (a : ℕ → ℤ)
    (hshift : ∀ j, P (j + r) = step m u v (P j))
    (hx : ∀ j, (P j).1 = m * a j - 1) :
    ∃ b : ℤ, ∀ j, a (j+r+r) = 2*u*a (j+r) - a j + b := by
  obtain ⟨c,hc⟩ := hu
  refine ⟨-2*c, affine_of_ordered_shift hm hunit P a hshift hx _ ?_⟩
  linarith only [hc]

/-- Subtract successive affine rules. This is the extra lag in the homogeneous
constant-coefficient upper bound. -/
theorem homogeneous_of_affine_stride (a : ℕ → ℤ) (r : ℕ) (u b : ℤ)
    (ha : ∀ j, a (j+r+r) = 2*u*a (j+r) - a j + b) :
    ∀ j, a (j+1+r+r) =
      a (j+r+r) + 2*u*(a (j+1+r) - a (j+r)) - a (j+1) + a j := by
  intro j
  rw [ha (j+1), ha j]
  ring

end A081097.Assembly

namespace A081097.Assembly

open scoped BigOperators

/-- `p` is a period, not necessarily the least period. Lag is bounded by `d`.
The first permissible target index is `d` for this zero-based sequence. -/
def IntPeriodicAffine (a : ℕ → ℤ) (d p : ℕ) : Prop :=
  ∃ (c : ℕ → Fin d → ℤ) (b : ℕ → ℤ),
    (∀ n, c (n+p) = c n) ∧ (∀ n, b (n+p) = b n) ∧
    ∀ n, d ≤ n → a n = b n + ∑ i : Fin d, c n i * a (n-(i.val+1))

/-- A two-step shift with stride r really does give bounded lag 2r in
the conventional finite-list sense. -/
theorem intPeriodicAffine_of_stride (a : ℕ → ℤ) {r : ℕ} (hr : 0 < r) (u b : ℤ)
    (ha : ∀ j, a (j+r+r) = 2*u*a (j+r) - a j + b) :
    IntPeriodicAffine a (2*r) 1 := by
  let i : Fin (2*r) := ⟨r-1, by omega⟩
  let k : Fin (2*r) := ⟨2*r-1, by omega⟩
  refine ⟨fun _ j => (if j=i then 2*u else 0) + (if j=k then -1 else 0),
    fun _ => b, fun _ => rfl, fun _ => rfl, ?_⟩
  intro n hn
  have hi : i.val+1 = r := by dsimp [i]; omega
  have hk : k.val+1 = 2*r := by dsimp [k]; omega
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  simp [hi, hk]
  have hh := ha (n-2*r)
  rw [show n-2*r+r+r=n by omega, show n-2*r+r=n-r by omega] at hh
  linarith only [hh]

/-- Simultaneous integer period/lag upper bound from the ordered shift
and an explicit bound on its number of streams. -/
theorem int_period_and_lag_of_count (a : ℕ → ℤ) {m r : ℕ} (hm : 0 < m)
    (hr : 0 < r) (hcount : 2*r ≤ m) (u b : ℤ)
    (ha : ∀ j, a (j+r+r) = 2*u*a (j+r) - a j + b) :
    ∃ d p : ℕ, 0 < d ∧ d ≤ m ∧ 0 < p ∧ p ≤ m ∧ IntPeriodicAffine a d p :=
  ⟨2*r, 1, by omega, hcount, by omega, by omega, intPeriodicAffine_of_stride a hr u b ha⟩

end A081097.Assembly
