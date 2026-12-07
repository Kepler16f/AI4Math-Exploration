import Mathlib.Order.Fin.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

namespace A081097.Windows

/-- The half-open positive shells are indexed exactly once by a natural number. -/
theorem existsUnique_window (t e z : ℝ) (ht : 0 < t) (he : 1 < e) (hz : t ≤ z) :
    ∃! k : ℕ, t * e^k ≤ z ∧ z < t * e^(k+1) := by
  have h := (le_div_iff₀ ht).2 (by simpa using hz : 1 * t ≤ z)
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near h he
  have low : t * e ^ k ≤ z := by simpa [mul_comm] using (le_div_iff₀ ht).1 hk
  have high : z < t * e ^ (k+1) := by simpa [mul_comm] using (div_lt_iff₀ ht).1 hk'
  refine ⟨k, ⟨low,high⟩, ?_⟩
  intro l hl
  have hw : Monotone (fun i : ℕ => t * e^i) := by
    intro i j hij
    exact mul_le_mul_of_nonneg_left ((pow_right_strictMono₀ he).monotone hij) ht.le
  rcases lt_trichotomy l k with hlt | heq | hgt
  · exact False.elim ((not_lt_of_ge (le_trans (hw (Nat.succ_le_of_lt hlt)) low)) hl.2)
  · exact heq
  · exact False.elim ((not_lt_of_ge (le_trans (hw (Nat.succ_le_of_lt hgt)) hl.1)) high)

/-- The explicit enumeration of sorted shell seeds and their dilates. -/
noncomputable def interleave (r : ℕ) (hr : 0 < r) (seed : Fin r → ℝ) (e : ℝ) (j : ℕ) :
    ℝ :=
  seed ⟨j % r, Nat.mod_lt _ hr⟩ * e^(j/r)

theorem interleave_shift (r : ℕ) (hr : 0 < r) (seed : Fin r → ℝ) (e : ℝ) (j : ℕ) :
    interleave r hr seed e (j+r) = e * interleave r hr seed e j := by
  simp [interleave, Nat.add_div_right _ hr, pow_succ]
  ring

theorem interleave_range {r : ℕ} (hr : 0 < r) (seed : Fin r → ℝ) (e : ℝ) :
    Set.range (interleave r hr seed e) = {x | ∃ i : Fin r, ∃ k : ℕ, x = seed i * e^k} := by
  ext x
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨⟨j%r, Nat.mod_lt _ hr⟩,j/r,rfl⟩
  · rintro ⟨i,k,rfl⟩
    refine ⟨↑i + r*k, ?_⟩
    simp [interleave, Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt i.isLt,
      Nat.add_mod, Nat.mod_eq_of_lt i.isLt]

theorem interleave_strictMono {r : ℕ} (hr : 0 < r) {seed : Fin r → ℝ}
    (hsort : StrictMono seed) {t e : ℝ} (ht : 0 < t) (he : 1 < e)
    (hseed : ∀ i, t ≤ seed i ∧ seed i < t*e) :
    StrictMono (interleave r hr seed e) := by
  intro j k hjk
  have hdiv : j/r ≤ k/r := Nat.div_le_div_right hjk.le
  have epos : 0 < e := lt_trans zero_lt_one he
  rcases hdiv.eq_or_lt with heq | hlt
  · have hmod : j%r < k%r := by
      have hj := Nat.mod_add_div j r
      have hk := Nat.mod_add_div k r
      rw [heq] at hj
      omega
    simpa only [interleave, heq] using
      (mul_lt_mul_of_pos_right
        (hsort (show (⟨j%r, Nat.mod_lt _ hr⟩ : Fin r) < ⟨k%r, Nat.mod_lt _ hr⟩ from hmod))
        (pow_pos epos (k/r)))
  · have hj := hseed ⟨j%r, Nat.mod_lt _ hr⟩
    have hk := hseed ⟨k%r, Nat.mod_lt _ hr⟩
    calc
      interleave r hr seed e j < (t*e) * e^(j/r) :=
        mul_lt_mul_of_pos_right hj.2 (pow_pos epos _)
      _ = t * e^(j/r+1) := by rw [pow_succ]; ring
      _ ≤ t * e^(k/r) :=
        mul_le_mul_of_nonneg_left ((pow_right_strictMono₀ he).monotone (Nat.succ_le_of_lt hlt)) ht.le
      _ ≤ interleave r hr seed e k := mul_le_mul_of_nonneg_right hk.1 (pow_nonneg epos.le _)


theorem interleave_strictMonoRight {r : ℕ} (hr : 0 < r) {seed : Fin r → ℝ}
    (hsort : StrictMono seed) {t e : ℝ} (ht : 0 < t) (he : 1 < e)
    (hseed : ∀ i, t < seed i ∧ seed i ≤ t*e) :
    StrictMono (interleave r hr seed e) := by
  intro j k hjk
  have hdiv : j/r ≤ k/r := Nat.div_le_div_right hjk.le
  have epos : 0 < e := lt_trans zero_lt_one he
  rcases hdiv.eq_or_lt with heq | hlt
  · have hmod : j%r < k%r := by
      have hj := Nat.mod_add_div j r
      have hk := Nat.mod_add_div k r
      rw [heq] at hj
      omega
    simpa only [interleave, heq] using
      (mul_lt_mul_of_pos_right
        (hsort (show (⟨j%r, Nat.mod_lt _ hr⟩ : Fin r) < ⟨k%r, Nat.mod_lt _ hr⟩ from hmod))
        (pow_pos epos (k/r)))
  · have hj := hseed ⟨j%r, Nat.mod_lt _ hr⟩
    have hk := hseed ⟨k%r, Nat.mod_lt _ hr⟩
    calc
      interleave r hr seed e j ≤ (t*e) * e^(j/r) :=
        mul_le_mul_of_nonneg_right hj.2 (pow_nonneg epos.le _)
      _ = t * e^(j/r+1) := by rw [pow_succ]; ring
      _ ≤ t * e^(k/r) :=
        mul_le_mul_of_nonneg_left ((pow_right_strictMono₀ he).monotone (Nat.succ_le_of_lt hlt)) ht.le
      _ < interleave r hr seed e k := mul_lt_mul_of_pos_right hk.1 (pow_pos epos _)

end A081097.Windows

namespace A081097.Windows

/-- Any two strictly increasing listings of the same set agree term by term. -/
theorem equal_of_strictMono_of_range_eq {α : Type*} [LinearOrder α]
    {f g : ℕ → α} (hf : StrictMono f) (hg : StrictMono g)
    (hfg : Set.range f = Set.range g) : f = g := by
  have step : ∀ (h k : ℕ → α), StrictMono h → StrictMono k →
      Set.range h = Set.range k → ∀ (n : ℕ),
      (∀ j < n, h j = k j) → h n ≤ k n := by
    intro h k hh hk hr n hprev
    have hmem : k n ∈ Set.range h := by
      rw [hr]
      exact ⟨n,rfl⟩
    obtain ⟨j,hj⟩ := hmem
    have hn : n ≤ j := by
      by_contra hc
      have hjn : j < n := by omega
      have hy := hk hjn
      rw [← hprev j hjn, hj] at hy
      exact lt_irrefl _ hy
    simpa only [hj] using hh.monotone hn
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    exact le_antisymm (step f g hf hg hfg n ih)
      (step g f hg hf hfg.symm n fun j hj => (ih j hj).symm)

end A081097.Windows
