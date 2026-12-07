import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Periodic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open scoped BigOperators

/-! Recurrences from a finite interleaving of Pell streams. The two exponential
coordinates are kept separate, so the rigidity statements work for real
recurrence coefficients as well as rational ones. -/

namespace A081097
namespace Phases

/-- Two independent rational vectors express any target as a rational linear
combination. We use the determinant form to avoid any choice of a global basis. -/
theorem rational_span_pair (x y u v s t : ℚ) (hd : u * t - v * s ≠ 0) :
    ∃ a b : ℚ, x = a * u + b * s ∧ y = a * v + b * t := by
  refine ⟨(x * t - y * s) / (u * t - v * s),
    (u * y - v * x) / (u * t - v * s), ?_, ?_⟩
  all_goals
    field_simp [hd]
    ring

/-- The affine two-lag endpoint. The three coordinates of each phase are
the target and its two rolled-back predecessors. At each actual index the same
linear coordinate projection is used for all three vectors. -/
theorem rational_affine_lag_two
    (m : ℚ) (R : ℕ) (u : ℕ → ℚ)
    (V : ℕ → Fin 3 → ℚ × ℚ)
    (hdet : ∀ j, (V j 1).1 * (V j 2).2 - (V j 1).2 * (V j 2).1 ≠ 0)
    (hrepr : ∀ n, 2 ≤ n → ∃ a b : ℚ, ∀ i : Fin 3,
      u (n - i.val) = (a * (V (n % R) i).1 + b * (V (n % R) i).2 + 1) / m) :
    ∃ A B C : ℕ → ℚ, ∀ n, 2 ≤ n →
      u n = A (n % R) * u (n - 1) + B (n % R) * u (n - 2) + C (n % R) := by
  classical
  have h (j : ℕ) := rational_span_pair (V j 0).1 (V j 0).2
    (V j 1).1 (V j 1).2 (V j 2).1 (V j 2).2 (hdet j)
  choose A B hA hB using h
  refine ⟨A, B, fun j => (1 - A j - B j) / m, ?_⟩
  intro n hn
  obtain ⟨a, b, h⟩ := hrepr n hn
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  change u n = _ at h₀
  change u (n - 1) = _ at h₁
  change u (n - 2) = _ at h₂
  rw [h₀, h₁, h₂, hA (n % R), hB (n % R)]
  ring

/-- Direct rational two-lag bridge from a norm-one shift by `R`. The
determinant ratios are unchanged when both predecessors and target advance by
`R`. The coefficient phase `k % R` here is relative to the first legal target
`k + 2`. -/
theorem rational_lag_two_of_pell_shift
    {u X Y : ℕ → ℚ} {R : ℕ} {m a b : ℚ}
    (hunit : a ^ 2 - m * b ^ 2 = 1)
    (hu : ∀ n, u n = (X n + 1) / m)
    (hX : ∀ n, X (n + R) = a * X n + m * b * Y n)
    (hY : ∀ n, Y (n + R) = b * X n + a * Y n)
    (hdet : ∀ k, X (k + 1) * Y k - Y (k + 1) * X k ≠ 0) :
    ∃ A B C : ℕ → ℚ, ∀ k,
      u (k + 2) = A (k % R) * u (k + 1) + B (k % R) * u k + C (k % R) := by
  let D (i j : ℕ) := X i * Y j - Y i * X j
  let A (k : ℕ) := D (k + 2) k / D (k + 1) k
  let B (k : ℕ) := D (k + 1) (k + 2) / D (k + 1) k
  have hD (i j : ℕ) : D (i + R) (j + R) = D i j := by
    dsimp [D]
    rw [hX i, hX j, hY i, hY j]
    linear_combination (X i * Y j - Y i * X j) * hunit
  have pA : Function.Periodic A R := by
    intro k
    dsimp only [A]
    rw [show k + R + 2 = k + 2 + R by omega, show k + R + 1 = k + 1 + R by omega,
      hD, hD]
  have pB : Function.Periodic B R := by
    intro k
    dsimp only [B]
    rw [show k + R + 2 = k + 2 + R by omega, show k + R + 1 = k + 1 + R by omega,
      hD, hD]
  refine ⟨A, B, fun k => (1 - A k - B k) / m, ?_⟩
  intro k
  change u (k + 2) = A (k % R) * u (k + 1) + B (k % R) * u k +
    (1 - A (k % R) - B (k % R)) / m
  rw [pA.map_mod_nat, pB.map_mod_nat, hu (k + 2), hu (k + 1), hu k]
  have hc : X (k + 2) = A k * X (k + 1) + B k * X k := by
    dsimp [A, B, D]
    field_simp [hdet k]
    ring
  rw [hc]
  ring

/-- Exponential interleaving in the form used by the phase proofs. The second
coordinate is carried with the inverse multiplier. -/
structure ExponentialPhases (u : ℕ → ℝ) (R : ℕ) (r : ℝ) where
  A : ℕ → ℝ
  B : ℕ → ℝ
  c : ℝ
  val : ∀ n, u n = A n + B n + c
  step_A : ∀ n, A (n + R) = A n * r
  step_B : ∀ n, B (n + R) = B n / r

/-- Produce exponential phases directly from the quadratic-coordinate Pell
shift; the inverse multiplier follows from the norm-one identity. -/
noncomputable def exponential_of_pell_shift
    {u X Y : ℕ → ℝ} {R : ℕ} {m s a b : ℝ}
    (hm : m ≠ 0) (hs : s ^ 2 = m) (hunit : a ^ 2 - m * b ^ 2 = 1)
    (hu : ∀ n, u n = (X n + 1) / m)
    (hX : ∀ n, X (n + R) = a * X n + m * b * Y n)
    (hY : ∀ n, Y (n + R) = b * X n + a * Y n) :
    ExponentialPhases u R (a + s * b) := by
  have hε : (a - s * b) * (a + s * b) = 1 := by
    rw [← hs] at hunit
    linear_combination hunit
  have hr : a + s * b ≠ 0 := by
    intro h
    rw [h, mul_zero] at hε
    exact zero_ne_one hε
  have plus (x y : ℝ) : (a * x + m * b * y) + s * (b * x + a * y) =
      (x + s * y) * (a + s * b) := by rw [← hs]; ring
  have minus (x y : ℝ) : (a * x + m * b * y) - s * (b * x + a * y) =
      (x - s * y) * (a - s * b) := by rw [← hs]; ring
  refine ⟨fun n => (X n + s * Y n) / (2 * m),
    fun n => (X n - s * Y n) / (2 * m), 1 / m, ?_, ?_, ?_⟩
  · intro n
    rw [hu]
    field_simp [hm]
    ring
  · intro n
    change (X (n + R) + s * Y (n + R)) / (2 * m) = (X n + s * Y n) / (2 * m) * (a + s * b)
    rw [hX, hY, plus]
    ring
  · intro n
    change (X (n + R) - s * Y (n + R)) / (2 * m) = (X n - s * Y n) / (2 * m) / (a + s * b)
    rw [hX, hY, minus]
    apply (eq_div_iff hr).2
    calc
      (X n - s * Y n) * (a - s * b) / (2 * m) * (a + s * b) =
        (X n - s * Y n) / (2 * m) * ((a - s * b) * (a + s * b)) := by ring
      _ = (X n - s * Y n) / (2 * m) := by rw [hε, mul_one]

theorem ExponentialPhases.advance_A {u R r}
    (E : ExponentialPhases u R r) (n k : ℕ) :
    E.A (n + R * k) = E.A n * r ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, E.step_A, ih, pow_succ, mul_assoc]

theorem ExponentialPhases.advance_B {u R r}
    (E : ExponentialPhases u R r) (n k : ℕ) :
    E.B (n + R * k) = E.B n / r ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, E.step_B, ih, pow_succ, div_div]

/-- Vanishing at arbitrarily large indices suffices: multiplying by the
positive exponential reduces to a quadratic with three distinct roots. -/
theorem exponential_tail_rigidity {r a b c : ℝ} (hr : 1 < r)
    (h : ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ a * r ^ k + b / r ^ k + c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  obtain ⟨k₁, _, h₁⟩ := h 0
  obtain ⟨k₂, hk₂, h₂⟩ := h (k₁ + 1)
  obtain ⟨k₃, hk₃, h₃⟩ := h (k₂ + 1)
  have hpow : StrictMono (fun k : ℕ => r ^ k) := pow_right_strictMono₀ hr
  let x := r ^ k₁
  let y := r ^ k₂
  let z := r ^ k₃
  have hxy : x < y := hpow (by omega)
  have hyz : y < z := hpow (by omega)
  have hx : x ≠ 0 := ne_of_gt (pow_pos (lt_trans zero_lt_one hr) _)
  have hy : y ≠ 0 := ne_of_gt (pow_pos (lt_trans zero_lt_one hr) _)
  have hz : z ≠ 0 := ne_of_gt (pow_pos (lt_trans zero_lt_one hr) _)
  change a * x + b / x + c = 0 at h₁
  change a * y + b / y + c = 0 at h₂
  change a * z + b / z + c = 0 at h₃
  have q (s : ℝ) (hs : s ≠ 0) (hs' : a * s + b / s + c = 0) :
      a * s * s + c * s + b = 0 := by
    have hh := congrArg (fun t : ℝ => t * s) hs'
    simpa [add_mul, div_mul_cancel₀ _ hs, add_comm, add_assoc, add_left_comm] using hh
  have qx := q x hx h₁
  have qy := q y hy h₂
  have qz := q z hz h₃
  have H₁ : (y - x) * (a * (y + x) + c) = 0 := by
    linear_combination qy - qx
  have H₂ : (z - y) * (a * (z + y) + c) = 0 := by
    linear_combination qz - qy
  have e₁ := (mul_eq_zero.mp H₁).resolve_left (sub_ne_zero.mpr (ne_of_gt hxy))
  have e₂ := (mul_eq_zero.mp H₂).resolve_left (sub_ne_zero.mpr (ne_of_gt hyz))
  have hh : a * (z - x) = 0 := by linear_combination e₂ - e₁
  have ha := (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr (ne_of_gt (lt_trans hxy hyz)))
  have hc : c = 0 := by simpa [ha] using e₁
  exact ⟨ha, by simpa [ha, hc] using qx, hc⟩

/-- In a pair of compatible residue classes there are arbitrarily late targets
at a specified stream phase. The multiplication by `p * R` preserves both
residues, and also makes the difference from `n` nonnegative. -/
theorem shift_hits_residue {p R n q : ℕ} (hp : 0 < p) (hR : 0 < R)
    (hq : q < p) (h : n ≡ q [MOD R.gcd p]) :
    ∀ N, ∃ k, N ≤ k ∧ (n + R * k) % p = q := by
  intro N
  let a := Nat.chineseRemainder' h
  let t := n + R * N
  let v := (a : ℕ) + p * R * t
  have htt : 1 ≤ p * R := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.ne_of_gt hp) (Nat.ne_of_gt hR))
  have hvN : t ≤ v := by
    have hh := Nat.mul_le_mul_right t htt
    simp only [one_mul] at hh
    unfold v
    omega
  have hnv : n ≤ v := by unfold t at hvN; omega
  have hp0 : p * R * t ≡ 0 [MOD p] :=
    Nat.modEq_zero_iff_dvd.mpr ⟨R * t, by ring⟩
  have hR0 : p * R * t ≡ 0 [MOD R] :=
    Nat.modEq_zero_iff_dvd.mpr ⟨p * t, by ring⟩
  have hvp : v ≡ q [MOD p] := by simpa [v] using a.property.2.add hp0
  have hvR : n ≡ v [MOD R] := by simpa [v] using (a.property.1.add hR0).symm
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hnv).mp hvR
  have he : v = n + R * k := by omega
  have hle : R * N ≤ R * k := by unfold t at hvN; omega
  have hN : N ≤ k := Nat.le_of_mul_le_mul_left hle hR
  exact ⟨k, hN, by
    have e : v % p = q % p := hvp
    simpa [he, Nat.mod_eq_of_lt hq] using e⟩

/-- The residual at a fixed target, with coefficients fixed independently of
the index modulo any prescribed period. Lag `i+1` corresponds to `i : Fin L`. -/
def affineAt (u : ℕ → ℝ) {L : ℕ} (c : Fin L → ℝ) (b : ℝ) (n : ℕ) : Prop :=
  u n = b + ∑ i : Fin L, c i * u (n - (i.val + 1))

theorem ExponentialPhases.affine_residual {u R r} (E : ExponentialPhases u R r)
    {L n : ℕ} (hn : L ≤ n) (c : Fin L → ℝ) (b : ℝ) (k : ℕ) :
    affineAt u c b (n + R * k) ↔
      (E.A n - ∑ i : Fin L, c i * E.A (n - (i.val + 1))) * r ^ k +
      (E.B n - ∑ i : Fin L, c i * E.B (n - (i.val + 1))) / r ^ k +
      (E.c - b - ∑ i : Fin L, c i * E.c) = 0 := by
  have hl (i : Fin L) : n + R * k - (i.val + 1) = (n - (i.val + 1)) + R * k := by
    have hi := i.isLt
    omega
  have hf (i : Fin L) : u (n + R * k - (i.val + 1)) =
      E.A (n - (i.val + 1)) * r ^ k + E.B (n - (i.val + 1)) / r ^ k + E.c := by
    rw [hl, E.val, E.advance_A, E.advance_B]
  unfold affineAt
  conv_lhs =>
    lhs
    rw [E.val, E.advance_A, E.advance_B]
  simp only [hf, mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, ← mul_div_assoc,
    ← Finset.sum_div]
  constructor <;> intro h <;> linear_combination h

/-- The exact period-compression endpoint, including the eventual-to-all-time
implication and using real coefficients throughout. -/
theorem compress_eventual_period {u R r} (E : ExponentialPhases u R r)
    (hR : 0 < R) (hr : 1 < r) {p L : ℕ} (hp : 0 < p)
    (c : ℕ → Fin L → ℝ) (b : ℕ → ℝ) {N : ℕ}
    (h : ∀ n, N ≤ n → affineAt u (c (n % p)) (b (n % p)) n) :
    ∀ n, L ≤ n → affineAt u (c (n % (R.gcd p))) (b (n % (R.gcd p))) n := by
  intro n hn
  let q := n % (R.gcd p)
  have hdpos : 0 < R.gcd p := Nat.gcd_pos_of_pos_left p hR
  have hq : q < p := lt_of_lt_of_le (Nat.mod_lt _ hdpos) (Nat.gcd_le_right p hp)
  have hmod : n ≡ q [MOD R.gcd p] := (Nat.mod_modEq n (R.gcd p)).symm
  have h0 (M : ℕ) : ∃ k, M ≤ k ∧ affineAt u (c q) (b q) (n + R * k) := by
    obtain ⟨k, hk, hqk⟩ := shift_hits_residue hp hR hq hmod (max M N)
    have hkN : N ≤ k := le_trans (le_max_right _ _) hk
    have hh : N ≤ n + R * k := by
      have hk' : k ≤ R * k := by simpa using Nat.mul_le_mul_right k hR
      omega
    refine ⟨k, le_trans (le_max_left _ _) hk, ?_⟩
    simpa [hqk] using h (n + R * k) hh
  obtain ⟨ha, hb, hc⟩ := exponential_tail_rigidity hr (fun M => by
    obtain ⟨k, hk, hh⟩ := h0 M
    exact ⟨k, hk, (E.affine_residual hn (c q) (b q) k).mp hh⟩)
  have hex := (E.affine_residual hn (c q) (b q) 0).mpr (by simp [ha, hb, hc])
  simpa [q] using hex

/-- Conversely a recurrence with a divisor period can always be read with
any multiple period, without increasing its lag. -/
theorem lift_period {u : ℕ → ℝ} {d p L : ℕ} (hdp : d ∣ p)
    (c : ℕ → Fin L → ℝ) (b : ℕ → ℝ)
    (h : ∀ n, L ≤ n → affineAt u (c (n % d)) (b (n % d)) n) :
    ∀ n, L ≤ n → affineAt u (c ((n % p) % d)) (b ((n % p) % d)) n := by
  intro n hn
  have hm : (n % p) % d = n % d := (Nat.mod_modEq n p).of_dvd hdp
  simpa [hm] using h n hn

/-- Nonzero determinant of adjacent exponential coordinates excludes *all*
eventual affine lag-one recurrences with periodic real coefficients. Only
one adjacent pair of coordinates need be considered. -/
theorem no_eventual_affine_lag_one {u R r}
    (E : ExponentialPhases u R r) (hR : 0 < R) (hr : 1 < r)
    (n : ℕ) (hn : 0 < n)
    (hd : E.A n * E.B (n - 1) - E.B n * E.A (n - 1) ≠ 0)
    {p : ℕ} (hp : 0 < p) (a b : ℕ → ℝ) (N : ℕ) :
    ¬ (∀ j, N ≤ j → u j = a (j % p) * u (j - 1) + b (j % p)) := by
  intro h
  let q := n % p
  have hq : q < p := Nat.mod_lt _ hp
  have hmod : n ≡ q [MOD R.gcd p] :=
    (Nat.mod_modEq n p).symm.of_dvd (Nat.gcd_dvd_right R p)
  have h0 (M : ℕ) : ∃ k, M ≤ k ∧
        (E.A n - a q * E.A (n - 1)) * r ^ k +
        (E.B n - a q * E.B (n - 1)) / r ^ k +
        (E.c - a q * E.c - b q) = 0 := by
    obtain ⟨k, hk, hqk⟩ := shift_hits_residue hp hR hq hmod (max M N)
    refine ⟨k, le_trans (le_max_left _ _) hk, ?_⟩
    have hkN : N ≤ k := le_trans (le_max_right _ _) hk
    have hh : N ≤ n + R * k := by
      have hk' : k ≤ R * k := by simpa using Nat.mul_le_mul_right k hR
      omega
    have hh' := h (n + R * k) hh
    have hs : n + R * k - 1 = (n - 1) + R * k := by omega
    rw [hqk, hs, E.val (n + R * k), E.val ((n - 1) + R * k),
      E.advance_A, E.advance_B, E.advance_A, E.advance_B] at hh'
    rw [sub_mul, sub_div, mul_div_assoc]
    linear_combination hh'
  obtain ⟨ha, hb, _⟩ := exponential_tail_rigidity hr h0
  apply hd
  linear_combination E.B (n - 1) * ha - E.A (n - 1) * hb

/-- The real no-lag-one conclusion stated directly on Pell coordinates.
For this lower bound it suffices to certify one nonzero adjacent determinant. -/
theorem no_lag_one_of_pell_shift
    {u X Y : ℕ → ℝ} {R : ℕ} {m s a b : ℝ}
    (hR : 0 < R) (hr : 1 < a + s * b) (hm : m ≠ 0) (hs0 : s ≠ 0)
    (hs : s ^ 2 = m) (hunit : a ^ 2 - m * b ^ 2 = 1)
    (hu : ∀ n, u n = (X n + 1) / m)
    (hX : ∀ n, X (n + R) = a * X n + m * b * Y n)
    (hY : ∀ n, Y (n + R) = b * X n + a * Y n)
    (n : ℕ) (hn : 0 < n) (hd : X n * Y (n - 1) - Y n * X (n - 1) ≠ 0)
    {p : ℕ} (hp : 0 < p) (A B : ℕ → ℝ) (N : ℕ) :
    ¬ (∀ j, N ≤ j → u j = A (j % p) * u (j - 1) + B (j % p)) := by
  refine no_eventual_affine_lag_one (exponential_of_pell_shift hm hs hunit hu hX hY)
    hR hr n hn ?_ hp A B N
  change (X n + s * Y n) / (2 * m) * ((X (n - 1) - s * Y (n - 1)) / (2 * m)) -
    (X n - s * Y n) / (2 * m) * ((X (n - 1) + s * Y (n - 1)) / (2 * m)) ≠ 0
  have hh :
      (X n + s * Y n) / (2 * m) * ((X (n - 1) - s * Y (n - 1)) / (2 * m)) -
        (X n - s * Y n) / (2 * m) * ((X (n - 1) + s * Y (n - 1)) / (2 * m)) =
        (-2 * s) * (X n * Y (n - 1) - Y n * X (n - 1)) / ((2 * m) ^ 2) := by
    field_simp [hm]
    ring
  rw [hh]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) hs0) hd)
    (pow_ne_zero _ (mul_ne_zero two_ne_zero hm))

end Phases
end A081097
