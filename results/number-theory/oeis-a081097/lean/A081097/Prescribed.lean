import A081097.Main
import A081097.FloorPeriods
import A081097.RealOrders

namespace A081097

open scoped BigOperators

def HasEventuallyPeriodicAffine (a : ℕ → ℝ) (d p : ℕ) : Prop :=
  ∃ (c : ℕ → Fin d → ℝ) (b : ℕ → ℝ) (N : ℕ),
    ∀ n, N ≤ n → Phases.affineAt a (c (n%p)) (b (n%p)) n

def HasEventuallyPeriodicHomogeneous (a : ℕ → ℝ) (d p : ℕ) : Prop :=
  ∃ (c : ℕ → Fin d → ℝ) (N : ℕ),
    ∀ n, N ≤ n → Phases.affineAt a (c (n%p)) 0 n

private theorem reverse_sum (a : ℕ → ℝ) {d : ℕ} (c : Fin d → ℝ) (n : ℕ) :
    (∑ i : Fin d, c i * a (n+d-(i.val+1))) =
      ∑ i : Fin d, c i.rev * a (n+i) := by
  classical
  rw [← Equiv.sum_comp Fin.revPerm (fun i : Fin d => c i * a (n+d-(i.val+1)))]
  apply Finset.sum_congr rfl
  intro i _
  change c i.rev * a (n+d-(i.rev.val+1)) = _
  have h : n+d-(i.rev.val+1)=n+i.val := by
    rw [Fin.val_rev]
    have := i.isLt
    omega
  rw [h]

private theorem reduce_to_constant_affine {u : ℕ → ℝ} {R : ℕ} {e : ℝ}
    (E : Phases.ExponentialPhases u R e) (hR : 0 < R) (he : 1 < e)
    {d p : ℕ} (hp : 0 < p) (hg : R.gcd p = 1)
    (h : HasEventuallyPeriodicAffine u d p) :
    RealOrders.HasEventuallyAffineRecurrence u d := by
  obtain ⟨c,b,N,h⟩ := h
  have hc := Phases.compress_eventual_period E hR he hp c b h
  rw [hg] at hc
  refine ⟨fun i => c 0 i.rev,b 0,0,fun n _ => ?_⟩
  have hx := hc (n+d) (by omega)
  simp only [Nat.mod_one, Phases.affineAt] at hx
  rw [reverse_sum] at hx
  exact hx

private theorem reduce_to_constant_homogeneous {u : ℕ → ℝ} {R : ℕ} {e : ℝ}
    (E : Phases.ExponentialPhases u R e) (hR : 0 < R) (he : 1 < e)
    {d p : ℕ} (hp : 0 < p) (hg : R.gcd p = 1)
    (h : HasEventuallyPeriodicHomogeneous u d p) :
    RealOrders.HasEventuallyHomogeneousRecurrence u d := by
  obtain ⟨c,N,h⟩ := h
  have hc := Phases.compress_eventual_period E hR he hp c (fun _ => 0) h
  rw [hg] at hc
  refine ⟨fun i => c 0 i.rev,0,fun n _ => ?_⟩
  have hx := hc (n+d) (by omega)
  simp only [Nat.mod_one, Phases.affineAt, zero_add] at hx
  rw [reverse_sum] at hx
  exact hx

private theorem lift_constant_affine (a : ℕ → ℕ) {d p : ℕ}
    (h : HasEventuallyAffineRecurrence (fun n => (a n : ℚ)) d) :
    HasEventuallyPeriodicAffine (fun n => (a n : ℝ)) d p := by
  obtain ⟨c,b,N,h⟩ := h
  refine ⟨fun _ i => (c i.rev : ℝ), fun _ => (b : ℝ), N+d, ?_⟩
  intro n hn
  let k := n-d
  have hk : k+d=n := by dsimp [k]; omega
  have H := h k (by dsimp [k]; omega)
  have H' : (a (k+d) : ℝ) = (b : ℝ) + ∑ i : Fin d, (c i : ℝ)*(a (k+i) : ℝ) := by
    exact_mod_cast H
  rw [← hk]
  change (a (k+d) : ℝ) = (b : ℝ) +
    ∑ i : Fin d, (c i.rev : ℝ) * (a (k+d-(i.val+1)) : ℝ)
  rw [reverse_sum (fun j => (a j : ℝ)) (fun i => (c i.rev : ℝ)) k]
  simpa using H'

private theorem lift_constant_homogeneous (a : ℕ → ℕ) {d p : ℕ}
    (h : HasEventuallyHomogeneousRecurrence (fun n => (a n : ℚ)) d) :
    HasEventuallyPeriodicHomogeneous (fun n => (a n : ℝ)) d p := by
  obtain ⟨c,N,h⟩ := h
  refine ⟨fun _ i => (c i.rev : ℝ), N+d, ?_⟩
  intro n hn
  let k := n-d
  have hk : k+d=n := by dsimp [k]; omega
  have H := h k (by dsimp [k]; omega)
  have H' : (a (k+d) : ℝ) = ∑ i : Fin d, (c i : ℝ)*(a (k+i) : ℝ) := by
    exact_mod_cast H
  rw [← hk]
  change (a (k+d) : ℝ) = (0 : ℝ) +
    ∑ i : Fin d, (c i.rev : ℝ) * (a (k+d-(i.val+1)) : ℝ)
  rw [reverse_sum (fun j => (a j : ℝ)) (fun i => (c i.rev : ℝ)) k]
  simpa using H'


private theorem real_eq_of_integer_model {m : ℕ} (M : Sequence.FloorModel m)
    (q : ℕ → ℤ) (h : (fun j => (M.a j : ℤ)) = q) :
    (fun j => (M.a j : ℝ)) = (fun j => (q j : ℝ)) := by
  funext j
  have hx := congrFun h j
  exact_mod_cast hx

/-- The prescribed period is a period, not necessarily the least one.
This characterization allows real coefficients and eventual validity. -/
theorem prescribed_affine_classification {m : ℕ} (hm : 2 ≤ m) (hn : ∀ q : ℕ, m ≠ q^2)
    {a : ℕ → ℕ} (ha : IsLiteralSequence m a) :
    (∃ d ≤ m, HasEventuallyPeriodicAffine (fun j => (a j : ℝ)) d m) ↔
      m ≠ 5 ∧ m ≠ 13 := by
  constructor
  · rintro ⟨d,hd,h⟩
    refine ⟨?_,?_⟩
    · intro he
      subst m
      obtain ⟨M,hR,hseq⟩ := SpecialSequences.literal_model_seq5
      have heq := Windows.equal_of_strictMono_of_range_eq ha.1 M.sorted (ha.2.trans M.range_eq.symm)
      rw [heq] at h
      obtain ⟨E⟩ := (M.real_phase_and_no_lag_one (by decide)).1
      have hg : M.S.r.gcd 5 = 1 := by rw [hR]; decide
      have hC := reduce_to_constant_affine E M.S.pos M.unit_gt (by decide) hg h
      rw [real_eq_of_integer_model M _ hseq] at hC
      exact RealOrders.seq5_no_small_affine (by omega) hC
    · intro he
      subst m
      obtain ⟨M,hR,hseq⟩ := SpecialSequences.literal_model_seq13
      have heq := Windows.equal_of_strictMono_of_range_eq ha.1 M.sorted (ha.2.trans M.range_eq.symm)
      rw [heq] at h
      obtain ⟨E⟩ := (M.real_phase_and_no_lag_one (by decide)).1
      have hg : M.S.r.gcd 13 = 1 := by rw [hR]; decide
      have hC := reduce_to_constant_affine E M.S.pos M.unit_gt (by decide) hg h
      rw [real_eq_of_integer_model M _ hseq] at hC
      exact RealOrders.seq13_no_small_affine (by omega) hC
  · intro h
    obtain ⟨d,hd,hc⟩ := (affine_classification hm hn ha).2 h
    exact ⟨d,hd,lift_constant_affine a hc⟩

/-- The prescribed period is a period, not necessarily the least one.
This characterization allows real coefficients and eventual validity. -/
theorem prescribed_homogeneous_classification {m : ℕ} (hm : 2 ≤ m) (hn : ∀ q : ℕ, m ≠ q^2)
    {a : ℕ → ℕ} (ha : IsLiteralSequence m a) :
    (∃ d ≤ m, HasEventuallyPeriodicHomogeneous (fun j => (a j : ℝ)) d m) ↔
      m ≠ 2 ∧ m ≠ 5 ∧ m ≠ 13 := by
  constructor
  · rintro ⟨d,hd,h⟩
    refine ⟨?_,?_,?_⟩
    · intro he
      subst m
      obtain ⟨M,hR,hseq⟩ := SpecialSequences.literal_model_seq2
      have heq := Windows.equal_of_strictMono_of_range_eq ha.1 M.sorted (ha.2.trans M.range_eq.symm)
      rw [heq] at h
      obtain ⟨E⟩ := (M.real_phase_and_no_lag_one (by decide)).1
      have hg : M.S.r.gcd 2 = 1 := by rw [hR]; decide
      have hC := reduce_to_constant_homogeneous E M.S.pos M.unit_gt (by decide) hg h
      rw [real_eq_of_integer_model M _ hseq] at hC
      exact RealOrders.seq2_no_small_homogeneous (by omega) hC
    · intro he
      subst m
      obtain ⟨M,hR,hseq⟩ := SpecialSequences.literal_model_seq5
      have heq := Windows.equal_of_strictMono_of_range_eq ha.1 M.sorted (ha.2.trans M.range_eq.symm)
      rw [heq] at h
      obtain ⟨E⟩ := (M.real_phase_and_no_lag_one (by decide)).1
      have hg : M.S.r.gcd 5 = 1 := by rw [hR]; decide
      have hC := reduce_to_constant_homogeneous E M.S.pos M.unit_gt (by decide) hg h
      rw [real_eq_of_integer_model M _ hseq] at hC
      exact RealOrders.seq5_no_small_homogeneous (by omega) hC
    · intro he
      subst m
      obtain ⟨M,hR,hseq⟩ := SpecialSequences.literal_model_seq13
      have heq := Windows.equal_of_strictMono_of_range_eq ha.1 M.sorted (ha.2.trans M.range_eq.symm)
      rw [heq] at h
      obtain ⟨E⟩ := (M.real_phase_and_no_lag_one (by decide)).1
      have hg : M.S.r.gcd 13 = 1 := by rw [hR]; decide
      have hC := reduce_to_constant_homogeneous E M.S.pos M.unit_gt (by decide) hg h
      rw [real_eq_of_integer_model M _ hseq] at hC
      exact RealOrders.seq13_no_small_homogeneous (by omega) hC
  · intro h
    obtain ⟨d,hd,hc⟩ := (homogeneous_classification hm hn ha).2 h
    exact ⟨d,hd,lift_constant_homogeneous a hc⟩

end A081097
