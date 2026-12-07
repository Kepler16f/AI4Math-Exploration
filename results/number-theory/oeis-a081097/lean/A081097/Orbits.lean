import Mathlib.Data.Real.Sqrt
import Mathlib.NumberTheory.Pell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Tactic.FieldSimp

namespace A081097.Orbits

structure Coord where
  x : ℤ
  y : ℤ
  deriving DecidableEq

def mul (m : ℕ) (a b : Coord) : Coord :=
  ⟨a.x * b.x + (m : ℤ) * a.y * b.y, a.x * b.y + a.y * b.x⟩

def star (a : Coord) : Coord := ⟨a.x, -a.y⟩

def norm (m : ℕ) (a : Coord) : ℤ := a.x ^ 2 - (m : ℤ) * a.y ^ 2

noncomputable def emb (m : ℕ) (a : Coord) : ℝ :=
  (a.x : ℝ) + Real.sqrt (m : ℝ) * (a.y : ℝ)

def congr (m : ℕ) (a : Coord) : Prop := ∃ k : ℤ, a.x = (m : ℤ) * k - 1

def unitCongr (m : ℕ) (a : Coord) : Prop :=
  norm m a = 1 ∧ ∃ k : ℤ, a.x = (m : ℤ) * k + 1

def negNorm (m : ℕ) (a : Coord) : Prop :=
  norm m a = 1 - (m : ℤ) ∨ norm m a = 1 - 2 * (m : ℤ)

def admissible (m : ℕ) (a : Coord) : Prop :=
  negNorm m a ∧ congr m a ∧ 0 < emb m a

noncomputable def cutoff (m : ℕ) : ℝ := Real.sqrt (2 * (m : ℝ) - 1)

theorem norm_mul (m : ℕ) (a b : Coord) :
    norm m (mul m a b) = norm m a * norm m b := by
  unfold norm mul
  ring

theorem emb_mul (m : ℕ) (a b : Coord) :
    emb m (mul m a b) = emb m a * emb m b := by
  have H : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) :=
    Real.sq_sqrt (by positivity)
  unfold emb mul
  push_cast
  calc
    _ = ((a.x : ℝ) + Real.sqrt (m : ℝ) * (a.y : ℝ)) *
          ((b.x : ℝ) + Real.sqrt (m : ℝ) * (b.y : ℝ)) +
          ((m : ℝ) - Real.sqrt (m : ℝ) ^ 2) * (a.y : ℝ) * (b.y : ℝ) := by ring
    _ = _ := by rw [H]; ring

theorem mul_assoc (m : ℕ) (a b c : Coord) :
    mul m (mul m a b) c = mul m a (mul m b c) := by
  cases a; cases b; cases c
  simp only [mul, Coord.mk.injEq]
  constructor <;> ring

theorem mul_comm (m : ℕ) (a b : Coord) :
    mul m a b = mul m b a := by
  cases a; cases b
  simp only [mul, Coord.mk.injEq]
  constructor <;> ring

theorem mul_one (m : ℕ) (a : Coord) : mul m a ⟨1,0⟩ = a := by
  cases a
  simp [mul]

theorem one_mul (m : ℕ) (a : Coord) : mul m ⟨1,0⟩ a = a := by
  rw [mul_comm, mul_one]

theorem mul_star (m : ℕ) (a : Coord) : mul m a (star a) = ⟨norm m a, 0⟩ := by
  cases a
  simp only [mul, norm, star, Coord.mk.injEq]
  constructor <;> ring

theorem norm_star (m : ℕ) (a : Coord) : norm m (star a) = norm m a := by
  simp [norm, star]

theorem unitCongr_star {m : ℕ} {u : Coord} (hu : unitCongr m u) :
    unitCongr m (star u) := by
  exact ⟨(norm_star m u).trans hu.1, hu.2⟩

theorem unitCongr_mul {m : ℕ} {u v : Coord} (hu : unitCongr m u)
    (hv : unitCongr m v) : unitCongr m (mul m u v) := by
  obtain ⟨a, ha⟩ := hu.2
  obtain ⟨b, hb⟩ := hv.2
  refine ⟨by rw [norm_mul, hu.1, hv.1, _root_.mul_one], ?_⟩
  use (m : ℤ) * a * b + a + b + u.y * v.y
  simp only [mul, ha, hb]
  ring

theorem mul_preserves {m : ℕ} {u a : Coord} (hu : unitCongr m u)
    (hp : 0 < emb m u) (ha : admissible m a) :
    admissible m (mul m u a) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold negNorm at *
    simpa only [norm_mul, hu.1, _root_.one_mul] using ha.1
  · obtain ⟨k, hk⟩ := hu.2
    obtain ⟨l, hl⟩ := ha.2.1
    use (m : ℤ) * k * l - k + l + u.y * a.y
    simp only [mul, hk, hl]
    ring
  · rw [emb_mul]
    exact mul_pos hp ha.2.2

theorem emb_star_pos {m : ℕ} {u : Coord} (hu : norm m u = 1)
    (hp : 0 < emb m u) : 0 < emb m (star u) := by
  have H : emb m u * emb m (star u) = 1 := by
    rw [← emb_mul, mul_star, hu]
    simp [emb]
  by_contra h
  push_neg at h
  have H' := mul_nonpos_of_nonneg_of_nonpos hp.le h
  linarith

theorem emb_identity {m : ℕ} (a : Coord) :
    emb m a ^ 2 - 2 * (a.x : ℝ) * emb m a = -(norm m a : ℝ) := by
  have H : emb m a * emb m (star a) = (norm m a : ℝ) := by
    rw [← emb_mul, mul_star]
    simp [emb]
  have H' : emb m (star a) = 2 * (a.x : ℝ) - emb m a := by
    simp [emb, star]
    ring
  rw [H'] at H
  nlinarith

theorem norm_range {m : ℕ} (hm : 2 ≤ m) {a : Coord} (ha : admissible m a) :
    0 < -(norm m a : ℝ) ∧ -(norm m a : ℝ) ≤ 2 * (m : ℝ) - 1 := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rcases ha.1 with h | h <;> rw [h] <;> push_cast <;> constructor <;> linarith

theorem coord_lower {m : ℕ} (hm : 2 ≤ m) {a : Coord} (ha : congr m a)
    (hx : 0 < a.x) : (m : ℤ) - 1 ≤ a.x := by
  obtain ⟨k, hk⟩ := ha
  have hmZ : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hk' : 1 ≤ k := by
    by_contra hh
    have h0 : k ≤ 0 := by omega
    have hProd := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℤ) ≤ (m : ℤ) by omega) h0
    omega
  have hProd := mul_le_mul_of_nonneg_left hk' (show (0 : ℤ) ≤ (m : ℤ) by omega)
  omega

theorem cutoff_nonneg (m : ℕ) : 0 ≤ cutoff m := Real.sqrt_nonneg _

theorem cutoff_sq {m : ℕ} (hm : 2 ≤ m) : cutoff m ^ 2 = 2 * (m : ℝ) - 1 := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  exact Real.sq_sqrt (by linarith)

theorem cutoff_pos {m : ℕ} (hm : 2 ≤ m) : 0 < cutoff m := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  exact Real.sqrt_pos.2 (by linarith)

theorem emb_gt_two_x {m : ℕ} (hm : 2 ≤ m) {a : Coord} (ha : admissible m a) :
    2 * (a.x : ℝ) < emb m a := by
  have hp : 0 < emb m a := ha.2.2
  have H := emb_identity (m := m) a
  have hn := (norm_range hm ha).1
  by_contra h
  push_neg at h
  have H' := mul_nonneg hp.le (sub_nonneg.mpr h)
  nlinarith

theorem cutoff_iff {m : ℕ} (hm : 2 ≤ m) {a : Coord} (ha : admissible m a) :
    cutoff m < emb m a ↔ 0 < a.x := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hp : 0 < emb m a := ha.2.2
  have H := emb_identity (m := m) a
  have ht := cutoff_sq hm
  constructor
  · intro hz
    by_contra hn
    push_neg at hn
    have hx : (a.x : ℝ) ≤ 0 := by exact_mod_cast hn
    have hprod := mul_nonpos_of_nonpos_of_nonneg hx hp.le
    have hs := mul_pos (sub_pos.mpr hz)
      (show 0 < emb m a + cutoff m by linarith [cutoff_nonneg m])
    nlinarith [(norm_range hm ha).2]
  · intro hx
    have h := coord_lower hm ha.2.1 hx
    have hR : (m : ℝ) - 1 ≤ (a.x : ℝ) := by exact_mod_cast h
    have hB := emb_gt_two_x hm ha
    have hmt : cutoff m < (m : ℝ) := by
      by_contra hc
      push_neg at hc
      have hprod := mul_nonneg (sub_nonneg.mpr hc)
        (show 0 ≤ cutoff m + (m : ℝ) by linarith [cutoff_nonneg m])
      nlinarith [sq_nonneg ((m : ℝ) - 2)]
    linarith

theorem coord_y_pos {m : ℕ} (hm : 2 ≤ m) {a : Coord} (ha : admissible m a)
    (hx : 0 < a.x) : 0 < a.y := by
  by_contra h
  push_neg at h
  have hy : (a.y : ℝ) ≤ 0 := by exact_mod_cast h
  have xR : (0 : ℝ) < (a.x : ℝ) := by exact_mod_cast hx
  have H := mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg (m : ℝ)) hy
  have hE := emb_gt_two_x hm ha
  unfold emb at hE
  linarith

theorem emb_lt_two_x_add_two {m : ℕ} (hm : 2 ≤ m) {a : Coord} (ha : admissible m a)
    (hx : 0 < a.x) : emb m a < 2 * (a.x : ℝ) + 2 := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hl := coord_lower hm ha.2.1 hx
  have hlR : (m : ℝ) - 1 ≤ (a.x : ℝ) := by exact_mod_cast hl
  have hp : 0 < emb m a := ha.2.2
  have H := emb_identity (m := m) a
  by_contra h
  push_neg at h
  have H' := mul_nonneg hp.le (show 0 ≤ emb m a - 2 * (a.x : ℝ) - 2 by linarith)
  nlinarith [(norm_range hm ha).2]

theorem emb_mono_of_x_lt {m : ℕ} (hm : 2 ≤ m) {a b : Coord}
    (ha : admissible m a) (hb : admissible m b) (hx : 0 < a.x) (h : a.x < b.x) :
    emb m a < emb m b := by
  have h₀ : a.x + 1 ≤ b.x := by omega
  have h₁ : (a.x : ℝ) + 1 ≤ (b.x : ℝ) := by exact_mod_cast h₀
  linarith [emb_lt_two_x_add_two hm ha hx, emb_gt_two_x hm hb]



/-- A positive congruence-preserving Pell unit exists for every nonsquare parameter. -/
theorem exists_unit {m : ℕ} (hm : 2 ≤ m) (hns : ¬ IsSquare (m : ℤ)) :
    ∃ u : Coord, unitCongr m u ∧ 1 < emb m u := by
  have hmZ : 0 < (m : ℤ) := by exact_mod_cast (show 0 < m by omega)
  obtain ⟨w, hx, hy⟩ := Pell.Solution₁.exists_pos_of_not_isSquare hmZ hns
  let a : Coord := ⟨w.x, w.y⟩
  have hn : norm m a = 1 := w.prop
  have hE : 1 < emb m a := by
    have hxR : 1 < (w.x : ℝ) := by exact_mod_cast hx
    have hyR : 0 < (w.y : ℝ) := by exact_mod_cast hy
    have h := mul_nonneg (Real.sqrt_nonneg (m : ℝ)) hyR.le
    change 1 < (w.x : ℝ) + Real.sqrt (m : ℝ) * (w.y : ℝ)
    linarith
  refine ⟨mul m a a, ⟨?_, ?_⟩, ?_⟩
  · simp [norm_mul, hn]
  · use 2 * a.y ^ 2
    change a.x * a.x + (m : ℤ) * a.y * a.y = (m : ℤ) * (2 * a.y ^ 2) + 1
    unfold norm at hn
    nlinarith
  · rw [emb_mul]
    nlinarith [mul_pos (sub_pos.mpr hE) (show 0 < emb m a + 1 by linarith)]

/-- Iterate the integral multiplication action without using division on coordinates. -/
def iterate (m : ℕ) (u : Coord) : ℕ → Coord → Coord
  | 0, a => a
  | n + 1, a => mul m u (iterate m u n a)

theorem iterate_mul (m : ℕ) (u b : Coord) (n : ℕ) (a : Coord) :
    iterate m u n (mul m b a) = mul m b (iterate m u n a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [iterate, ih, ← mul_assoc]
    rw [mul_comm m u b]

theorem iterate_emb (m : ℕ) (u : Coord) (n : ℕ) (a : Coord) :
    emb m (iterate m u n a) = emb m u ^ n * emb m a := by
  induction n with
  | zero => simp [iterate]
  | succ n ih => simp only [iterate, emb_mul, ih, pow_succ]; ring

theorem iterate_preserves {m : ℕ} {u : Coord} (hu : unitCongr m u) (hp : 0 < emb m u)
    (n : ℕ) {a : Coord} (ha : admissible m a) : admissible m (iterate m u n a) := by
  induction n with
  | zero => exact ha
  | succ n ih => exact mul_preserves hu hp ih

theorem iterate_cancel {m : ℕ} {u : Coord} (hu : norm m u = 1) (n : ℕ) (a : Coord) :
    iterate m u n (iterate m (star u) n a) = a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change mul m u (iterate m u n (mul m (star u) (iterate m (star u) n a))) = a
    rw [iterate_mul, ih, ← mul_assoc, mul_star, hu, one_mul]

theorem iterate_inv_cancel {m : ℕ} {u : Coord} (hu : norm m u = 1) (n : ℕ) (a : Coord) :
    iterate m (star u) n (iterate m u n a) = a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change mul m (star u) (iterate m (star u) n (mul m u (iterate m u n a))) = a
    rw [iterate_mul, ih, ← mul_assoc, mul_comm m (star u) u, mul_star, hu, one_mul]

theorem emb_star_inv {m : ℕ} {u : Coord} (hu : norm m u = 1)
    (hp : 0 < emb m u) : emb m (star u) = (emb m u)⁻¹ := by
  have H : emb m (star u) * emb m u = 1 := by
    rw [← emb_mul, mul_comm m (star u) u, mul_star, hu]
    simp [emb]
  calc
    emb m (star u) = 1 / emb m u := (eq_div_iff hp.ne').2 H
    _ = _ := one_div _

theorem exists_shell {t z e : ℝ} (ht : 0 < t) (hz : t < z) (he : 1 < e) :
    ∃ n : ℕ, t * e ^ n < z ∧ z ≤ t * e ^ (n + 1) := by
  have hE : ∃ n : ℕ, z ≤ t * e ^ (n + 1) := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (z / t) he
    have h : z < t * e ^ n := by
      simpa [_root_.mul_comm] using (div_lt_iff₀ ht).1 hn
    exact ⟨n, h.le.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ he.le (Nat.le_succ n)) ht.le)⟩
  classical
  refine ⟨Nat.find hE, ?_, Nat.find_spec hE⟩
  cases hN : Nat.find hE with
  | zero => simpa using hz
  | succ n =>
    have hlt : n < Nat.find hE := by omega
    exact lt_of_not_ge (Nat.find_min hE hlt)

theorem shell_unique {t z e : ℝ} (ht : 0 < t) (he : 1 < e) {n r : ℕ}
    (hn : t * e ^ n < z ∧ z ≤ t * e ^ (n+1))
    (hr : t * e ^ r < z ∧ z ≤ t * e ^ (r+1)) : n = r := by
  apply le_antisymm
  · by_contra h
    have h' : r + 1 ≤ n := by omega
    have hB := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ he.le h') ht.le
    linarith [hn.1, hr.2]
  · by_contra h
    have h' : n + 1 ≤ r := by omega
    have hB := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ he.le h') ht.le
    linarith [hr.1, hn.2]

/-- The common shell uses a strict lower and weak upper endpoint. -/
def Seed (m : ℕ) (u a : Coord) : Prop :=
  admissible m a ∧ cutoff m < emb m a ∧ emb m a ≤ cutoff m * emb m u

theorem shell_of_seed {m : ℕ} {u a : Coord} (hu : 1 < emb m u) (hs : Seed m u a)
    (n : ℕ) :
    cutoff m * emb m u ^ n < emb m (iterate m u n a) ∧
    emb m (iterate m u n a) ≤ cutoff m * emb m u ^ (n+1) := by
  have hp : 0 < emb m u ^ n := by positivity
  rw [iterate_emb, pow_succ]
  constructor
  · simpa only [_root_.mul_comm (cutoff m) (emb m u ^ n)] using
      mul_lt_mul_of_pos_left hs.2.1 hp
  · calc
      _ ≤ emb m u ^ n * (cutoff m * emb m u) := mul_le_mul_of_nonneg_left hs.2.2 hp.le
      _ = _ := by ring

theorem reduce_to_seed {m : ℕ} (hm : 2 ≤ m) {u a : Coord}
    (hu : unitCongr m u) (he : 1 < emb m u)
    (ha : admissible m a) (hx : 0 < a.x) :
    ∃ n : ℕ, ∃ b : Coord, Seed m u b ∧ iterate m u n b = a := by
  have hp : 0 < emb m u := by linarith
  have ht := cutoff_pos hm
  have hz := (cutoff_iff hm ha).2 hx
  obtain ⟨n, hl, hr⟩ := exists_shell ht hz he
  let b := iterate m (star u) n a
  refine ⟨n, b, ⟨?_, ?_, ?_⟩, iterate_cancel hu.1 n a⟩
  · exact iterate_preserves (unitCongr_star hu) (emb_star_pos hu.1 hp) n ha
  · have hpow : 0 < emb m u ^ n := by positivity
    change cutoff m < emb m (iterate m (star u) n a)
    rw [iterate_emb, emb_star_inv hu.1 hp, inv_pow, ← div_eq_inv_mul]
    exact (lt_div_iff₀ hpow).2 hl
  · have hpow : 0 < emb m u ^ n := by positivity
    change emb m (iterate m (star u) n a) ≤ cutoff m * emb m u
    rw [iterate_emb, emb_star_inv hu.1 hp, inv_pow, ← div_eq_inv_mul]
    apply (div_le_iff₀ hpow).2
    calc
      _ ≤ cutoff m * emb m u ^ (n + 1) := hr
      _ = _ := by rw [pow_succ]; ring

theorem seed_decomposition_unique {m : ℕ} (hm : 2 ≤ m) {u a b : Coord}
    (hu : unitCongr m u) (he : 1 < emb m u)
    (ha : Seed m u a) (hb : Seed m u b) {n r : ℕ}
    (h : iterate m u n a = iterate m u r b) : n = r ∧ a = b := by
  have H := shell_of_seed he ha n
  have H' := shell_of_seed he hb r
  rw [← h] at H'
  have hn := shell_unique (cutoff_pos hm) he H H'
  subst r
  have eq := congrArg (iterate m (star u) n) h
  rw [iterate_inv_cancel hu.1, iterate_inv_cancel hu.1] at eq
  exact ⟨rfl, eq⟩

theorem iterates_shell_order {m : ℕ} {u a b : Coord} (he : 1 < emb m u)
    (ha : Seed m u a) (hb : Seed m u b) {n r : ℕ} (h : n < r)
    (hm : 2 ≤ m) : emb m (iterate m u n a) < emb m (iterate m u r b) := by
  have H := (shell_of_seed he ha n).2
  have H' := (shell_of_seed he hb r).1
  have hP := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ he.le (show n + 1 ≤ r by omega)) (cutoff_pos hm).le
  exact H.trans_lt (hP.trans_lt H')

theorem iterates_same_shell_order {m : ℕ} {u a b : Coord} (he : 1 < emb m u)
    (n : ℕ) :
    emb m (iterate m u n a) < emb m (iterate m u n b) ↔ emb m a < emb m b := by
  have hp : 0 < emb m u ^ n := by positivity
  rw [iterate_emb, iterate_emb, mul_lt_mul_left hp]



theorem eq_of_x_eq {m : ℕ} (hm : 2 ≤ m) {a b : Coord}
    (ha : admissible m a) (hb : admissible m b) (hp : 0 < a.x) (hx : a.x = b.x) :
    a = b := by
  have hmZ : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hbP : 0 < b.x := hx ▸ hp
  have up (c : Coord) (hc : admissible m c) : norm m c ≤ 1 - (m : ℤ) := by
    rcases hc.1 with h | h <;> omega
  have dn (c : Coord) (hc : admissible m c) : 1 - 2 * (m : ℤ) ≤ norm m c := by
    rcases hc.1 with h | h <;> omega
  have absurdY (d e : Coord) (hd : admissible m d) (he : admissible m e)
      (hdx : 0 < d.x) (hex : 0 < e.x) (hX : d.x = e.x) (hlt : d.y < e.y) : False := by
    have hD : 1 ≤ d.y := by have := coord_y_pos hm hd hdx; omega
    have h1 : 1 ≤ e.y - d.y := by omega
    have h2 : 3 ≤ e.y + d.y := by omega
    have hProd : 3 ≤ (e.y - d.y) * (e.y + d.y) := by
      have h := mul_le_mul h1 h2 (by norm_num : (0 : ℤ) ≤ 3)
        (show 0 ≤ e.y - d.y by omega)
      norm_num at h
      exact h
    have hBound := mul_le_mul_of_nonneg_left hProd (show (0 : ℤ) ≤ (m : ℤ) by omega)
    have hE : (m : ℤ) * ((e.y - d.y) * (e.y + d.y)) = norm m d - norm m e := by
      unfold norm
      rw [hX]
      ring
    rw [hE] at hBound
    have hU := up d hd
    have hL := dn e he
    omega
  have hy : a.y = b.y := by
    rcases lt_trichotomy a.y b.y with h | h | h
    · exact (absurdY a b ha hb hp hbP hx h).elim
    · exact h
    · exact (absurdY b a hb ha hbP hp hx.symm h).elim
  cases a
  cases b
  simp_all

theorem emb_lt_iff_x_lt {m : ℕ} (hm : 2 ≤ m) {a b : Coord}
    (ha : admissible m a) (hb : admissible m b) (hpa : 0 < a.x) (hpb : 0 < b.x) :
    emb m a < emb m b ↔ a.x < b.x := by
  constructor
  · intro h
    rcases lt_trichotomy a.x b.x with h1 | h1 | h1
    · exact h1
    · cases eq_of_x_eq hm ha hb hpa h1
      exact (lt_irrefl _ h).elim
    · exact (not_lt_of_gt (emb_mono_of_x_lt hm hb ha hpb h1) h).elim
  · exact emb_mono_of_x_lt hm ha hb hpa

theorem seeds_nonempty {m : ℕ} (hm : 2 ≤ m) {u : Coord}
    (hu : unitCongr m u) (he : 1 < emb m u) :
    ∃ a : Coord, Seed m u a := by
  let a : Coord := ⟨-1, 1⟩
  have ha : admissible m a := by
    refine ⟨Or.inl ?_, ⟨0, ?_⟩, ?_⟩
    · simp [norm, a]
    · simp [a]
    · have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have h1 : 1 < Real.sqrt (m : ℝ) := by
        have hs : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (by positivity)
        by_contra h
        push_neg at h
        have H := mul_nonneg (sub_nonneg.mpr h)
          (show 0 ≤ 1 + Real.sqrt (m : ℝ) by positivity)
        nlinarith
      simp [a, emb]
      linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (cutoff m / emb m a) he
  have hE : cutoff m < emb m (iterate m u n a) := by
    rw [iterate_emb]
    exact (div_lt_iff₀ ha.2.2).1 hn
  have ha' := iterate_preserves hu (by linarith : 0 < emb m u) n ha
  obtain ⟨q, b, hb, _⟩ := reduce_to_seed hm hu he ha' ((cutoff_iff hm ha').1 hE)
  exact ⟨b, hb⟩

theorem seeds_finite {m : ℕ} (hm : 2 ≤ m) (u : Coord) :
    Set.Finite {a : Coord | Seed m u a} := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hs : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (by positivity)
  have hS : 1 ≤ Real.sqrt (m : ℝ) := by
    by_contra h
    push_neg at h
    have H := mul_pos (sub_pos.mpr h)
      (show 0 < 1 + Real.sqrt (m : ℝ) by positivity)
    nlinarith
  obtain ⟨B, hB⟩ := exists_nat_gt (cutoff m * emb m u)
  let f : Coord → ℤ × ℤ := fun a => (a.x, a.y)
  let box : Set (ℤ × ℤ) :=
    Set.Icc (0 : ℤ) (B : ℤ) ×ˢ Set.Icc (0 : ℤ) (B : ℤ)
  have hbox : box.Finite := (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  apply Set.Finite.of_finite_image (f := f)
  · apply hbox.subset
    rintro _ ⟨a, ha, rfl⟩
    have ha : Seed m u a := ha
    have hx := (cutoff_iff hm ha.1).1 ha.2.1
    have hy := coord_y_pos hm ha.1 hx
    have hxR : (0 : ℝ) ≤ (a.x : ℝ) := by exact_mod_cast hx.le
    have hyR : (0 : ℝ) ≤ (a.y : ℝ) := by exact_mod_cast hy.le
    have H := mul_le_mul_of_nonneg_right hS hyR
    have hR : emb m a < (B : ℝ) := ha.2.2.trans_lt hB
    unfold emb at hR
    change (0 ≤ a.x ∧ a.x ≤ (B : ℤ)) ∧ (0 ≤ a.y ∧ a.y ≤ (B : ℤ))
    have Ux : (a.x : ℝ) ≤ (B : ℝ) := by nlinarith
    have Uy : (a.y : ℝ) ≤ (B : ℝ) := by nlinarith
    exact ⟨⟨hx.le, by exact_mod_cast Ux⟩, ⟨hy.le, by exact_mod_cast Uy⟩⟩
  · intro a _ b _ H
    have hx := congrArg Prod.fst H
    have hy := congrArg Prod.snd H
    cases a
    cases b
    simp_all [f]

/-- Integral-coordinate recurrence on a single orbit, before interleaving. -/
theorem iterate_x_recurrence {m : ℕ} {u : Coord} (hu : norm m u = 1)
    (a : Coord) (n : ℕ) :
    (iterate m u (n+2) a).x - 2 * u.x * (iterate m u (n+1) a).x +
      (iterate m u n a).x = 0 := by
  have hN : (u.x ^ 2 - (m : ℤ) * u.y ^ 2 - 1) = 0 := by
    unfold norm at hu
    omega
  simp only [iterate, mul]
  calc
    _ = -(u.x ^ 2 - (m : ℤ) * u.y ^ 2 - 1) * (iterate m u n a).x := by ring
    _ = _ := by simp [hN]


/-- The trace of a positive norm-one unit is twice its rational coordinate. -/
theorem unit_trace {m : ℕ} {u : Coord} (hu : norm m u = 1)
    (hp : 0 < emb m u) : emb m u + (emb m u)⁻¹ = 2 * (u.x : ℝ) := by
  rw [← emb_star_inv hu hp]
  simp [emb, star]
  ring

theorem unit_x_pos {m : ℕ} {u : Coord} (hu : norm m u = 1)
    (hp : 0 < emb m u) : 0 < u.x := by
  have h : 0 < emb m u + (emb m u)⁻¹ := add_pos hp (inv_pos.2 hp)
  have hx : 0 < (u.x : ℝ) := by linarith [unit_trace hu hp]
  exact_mod_cast hx

theorem unit_x_lt_of_emb_lt {m : ℕ} {u v : Coord}
    (hu : norm m u = 1) (hv : norm m v = 1)
    (h1 : 1 < emb m u) (h2 : emb m u < emb m v) : u.x < v.x := by
  let e := emb m u
  let f := emb m v
  have he : 1 < e := h1
  have hef : e < f := h2
  have hf : 1 < f := he.trans hef
  have hep : 0 < e := by linarith
  have hfp : 0 < f := by linarith
  have huT : e + e⁻¹ = 2 * (u.x : ℝ) := unit_trace hu hep
  have hvT : f + f⁻¹ = 2 * (v.x : ℝ) := unit_trace hv hfp
  have hprod : 1 < e * f := by
    have h := mul_lt_mul_of_pos_right he hfp
    linarith
  have H : (f - e) * (e * f - 1) =
      (e * f) * (2 * (v.x : ℝ) - 2 * (u.x : ℝ)) := by
    rw [← hvT, ← huT]
    field_simp [hep.ne', hfp.ne']
    ring
  have Hpos := mul_pos (sub_pos.mpr hef) (sub_pos.mpr hprod)
  rw [H] at Hpos
  have hR : (u.x : ℝ) < (v.x : ℝ) := by
    have H' := pos_of_mul_pos_right Hpos (mul_nonneg hep.le hfp.le)
    linarith
  exact_mod_cast hR

theorem unit_eq_one_of_emb_eq {m : ℕ} (hm : 2 ≤ m) {u : Coord}
    (hu : norm m u = 1) (he : emb m u = 1) : u = ⟨1,0⟩ := by
  have ht := unit_trace hu (show 0 < emb m u by rw [he]; norm_num)
  have hxR : (u.x : ℝ) = 1 := by rw [he] at ht; norm_num at ht; exact_mod_cast ht
  have hx : u.x = 1 := by exact_mod_cast hxR
  have hmR : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hs := Real.sqrt_pos.2 hmR
  have hprod : Real.sqrt (m : ℝ) * (u.y : ℝ) = 0 := by unfold emb at he; linarith
  have hyR : (u.y : ℝ) = 0 := (mul_eq_zero.mp hprod).resolve_left hs.ne'
  have hy : u.y = 0 := by exact_mod_cast hyR
  cases u
  simp_all

theorem iterate_unitCongr {m : ℕ} {u v : Coord} (hu : unitCongr m u)
    (hv : unitCongr m v) (n : ℕ) : unitCongr m (iterate m u n v) := by
  induction n with
  | zero => exact hv
  | succ n ih => exact unitCongr_mul hu ih

/-- The least positive admissible unit generates all admissible units of embedding at least one. -/
theorem exists_unit_generator {m : ℕ} (hm : 2 ≤ m) (hns : ¬ IsSquare (m : ℤ)) :
    ∃ u : Coord, unitCongr m u ∧ 1 < emb m u ∧
      ∀ v : Coord, unitCongr m v → 1 ≤ emb m v →
        ∃ n : ℕ, iterate m u n ⟨1,0⟩ = v := by
  let P (n : ℕ) : Prop := ∃ u : Coord, unitCongr m u ∧ 1 < emb m u ∧ u.x = (n : ℤ)
  have hP : ∃ n : ℕ, P n := by
    obtain ⟨u, hu, he⟩ := exists_unit hm hns
    have hx := unit_x_pos hu.1 (by linarith : 0 < emb m u)
    exact ⟨u.x.toNat, u, hu, he, (Int.toNat_of_nonneg hx.le).symm⟩
  classical
  obtain ⟨u, hu, he, hx⟩ := Nat.find_spec hP
  have minimal (v : Coord) (hv : unitCongr m v) (he' : 1 < emb m v) : u.x ≤ v.x := by
    have hx' := unit_x_pos hv.1 (by linarith : 0 < emb m v)
    have H : P v.x.toNat := ⟨v, hv, he', (Int.toNat_of_nonneg hx'.le).symm⟩
    have H' : (Nat.find hP : ℤ) ≤ (v.x.toNat : ℤ) := by exact_mod_cast Nat.find_min' hP H
    simpa only [← hx, Int.toNat_of_nonneg hx'.le] using H'
  refine ⟨u, hu, he, ?_⟩
  intro v hv hvE
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near hvE he
  let r := iterate m (star u) n v
  have hr : unitCongr m r := iterate_unitCongr (unitCongr_star hu) hv n
  have hrE : emb m r = emb m v / emb m u ^ n := by
    change emb m (iterate m (star u) n v) = _
    rw [iterate_emb, emb_star_inv hu.1 (by linarith), inv_pow, ← div_eq_inv_mul]
  have hpow : 0 < emb m u ^ n := by positivity
  have hr1 : 1 ≤ emb m r := by
    rw [hrE]
    apply (le_div_iff₀ hpow).2
    simpa using hn
  have hr2 : emb m r < emb m u := by
    rw [hrE]
    apply (div_lt_iff₀ hpow).2
    rw [pow_succ] at hn'
    simpa [_root_.mul_comm] using hn'
  have hre : emb m r = 1 := by
    apply le_antisymm _ hr1
    by_contra h
    have h' : 1 < emb m r := lt_of_not_ge h
    exact (not_lt_of_ge (minimal r hr h')) (unit_x_lt_of_emb_lt hr.1 hu.1 h' hr2)
  have hEq : r = ⟨1,0⟩ := unit_eq_one_of_emb_eq hm hr.1 hre
  refine ⟨n, ?_⟩
  rw [← hEq]
  exact iterate_cancel hu.1 n v

end A081097.Orbits
