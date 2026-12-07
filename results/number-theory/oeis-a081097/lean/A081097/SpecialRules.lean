import A081097.Assembly
import A081097.Certificates

namespace A081097.SpecialRules

open scoped BigOperators

/-- A real certificate needs only three adjacent blocks per phase:
any difference of affine stride solutions has a homogeneous three-block recurrence. -/
def residual (a : ℕ → ℤ) {d : ℕ} (p : ℕ) (c : ℕ → Fin d → ℤ)
    (b : ℕ → ℤ) (n : ℕ) : ℤ :=
  a n - b (n%p) - ∑ i : Fin d, c (n%p) i * a (n-(i.val+1))

theorem residue_three_blocks (a : ℕ → ℤ) {d r : ℕ} (hr : 0 < r) (K v : ℤ)
    (hs : ∀ j, a (j+r+r) = K*a (j+r) - a j + v)
    (c : ℕ → Fin d → ℤ) (b : ℕ → ℤ)
    (hinit : ∀ i : Fin r, ∀ k : Fin 3, residual a r c b (d+i.val+k.val*r) = 0) :
    Assembly.IntPeriodicAffine a d r := by
  have h3 (n : ℕ) : a (n+r+r+r) = (K+1)*a (n+r+r) - (K+1)*a (n+r)+a n := by
    have h := hs (n+r)
    have h' := hs n
    linear_combination h-h'
  let f := residual a r c b
  have hf (n : ℕ) (hn : d ≤ n) :
      f (n+r+r+r) = (K+1)*f (n+r+r) - (K+1)*f (n+r) + f n := by
    have H (i : Fin d) (k : ℕ) :
        n+k*r-(i.val+1) = n-(i.val+1)+k*r := by have := i.isLt; omega
    have H1 (i : Fin d) : n+r-(i.val+1) = n-(i.val+1)+r := by
      have := i.isLt; omega
    have H2 (i : Fin d) : n+r+r-(i.val+1) = n-(i.val+1)+r+r := by
      have := i.isLt; omega
    have H3 (i : Fin d) : n+r+r+r-(i.val+1) = n-(i.val+1)+r+r+r := by
      have := i.isLt; omega
    simp only [f,residual,Nat.add_mod_right,H1,H2,H3,h3]
    simp only [mul_sub,mul_add,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
    have hh (k : ℕ) :
        ∑ i : Fin d, c (n%r) i * ((K+1) * a (n-(i.val+1)+r+r)) =
        (K+1) * ∑ i : Fin d, c (n%r) i * a (n-(i.val+1)+r+r) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    have hh' :
        ∑ i : Fin d, c (n%r) i * ((K+1) * a (n-(i.val+1)+r)) =
        (K+1) * ∑ i : Fin d, c (n%r) i * a (n-(i.val+1)+r) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [hh 0,hh']
    ring
  have hf0 (i : Fin r) (k : ℕ) : f (d+i.val+k*r) = 0 := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hk : k < 3
      · exact hinit i ⟨k,hk⟩
      · let q := k-3
        have e0 : d+i.val+(q*r)+r+r+r = d+i.val+k*r := by
          have hq : q+3=k := by dsimp [q]; omega
          calc
            _ = d+i.val+(q+3)*r := by ring
            _ = _ := by rw [hq]
        have e1 : d+i.val+(q*r)+r+r = d+i.val+(q+2)*r := by ring
        have e2 : d+i.val+(q*r)+r = d+i.val+(q+1)*r := by ring
        rw [← e0, hf _ (by omega),e1,e2]
        rw [ih (q+2) (by dsimp [q]; omega),ih (q+1) (by dsimp [q]; omega),
          ih q (by dsimp [q]; omega)]
        ring
  refine ⟨fun n => c (n%r),fun n => b (n%r),fun n => by simp,fun n => by simp,?_⟩
  intro n hn
  let i : Fin r := ⟨(n-d)%r,Nat.mod_lt _ hr⟩
  have h := hf0 i ((n-d)/r)
  have hidx : d+i.val+((n-d)/r)*r=n := by
    dsimp [i]
    have h := Nat.mod_add_div (n-d) r
    rw [Nat.mul_comm r ((n-d)/r)] at h
    omega
  rw [hidx] at h
  unfold f residual at h
  linarith only [h]

/-- Convert the checked sparse coefficient table to a function on finite lags. -/
def tableCoefficient {d : ℕ} (rules : List (List (ℕ × ℤ) × ℤ))
    (phase : ℕ) (i : Fin d) : ℤ :=
  (rules.getD phase ([],0)).1.foldl
    (fun z entry => if entry.1 = i.val+1 then entry.2 else z) 0

def tableConstant (rules : List (List (ℕ × ℤ) × ℤ)) (phase : ℕ) : ℤ :=
  (rules.getD phase ([],0)).2

theorem seq5_integer_periodic : Assembly.IntPeriodicAffine Cert.seq5 4 4 := by
  refine residue_three_blocks Cert.seq5 (by decide) 322 (-64) ?_
    (tableCoefficient Cert.rules5) (tableConstant Cert.rules5) ?_
  · intro n
    simpa [sub_eq_add_neg, Nat.add_assoc] using Cert.seq5_shift n
  · decide

theorem seq13_integer_periodic : Assembly.IntPeriodicAffine Cert.seq13 7 7 := by
  refine residue_three_blocks Cert.seq13 (by decide) 1684802 (-129600) ?_
    (tableCoefficient Cert.rules13) (tableConstant Cert.rules13) ?_
  · intro n
    simpa [sub_eq_add_neg, Nat.add_assoc] using Cert.seq13_shift n
  · decide

end A081097.SpecialRules
