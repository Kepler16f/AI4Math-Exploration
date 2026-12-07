import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace A081097.Independence

private theorem cross_norm {m x X y Y D E : ℕ}
    (hd : (m : ℤ)*(y : ℤ)^2 = (x : ℤ)^2+(D : ℤ))
    (he : (m : ℤ)*(Y : ℤ)^2 = (X : ℤ)^2+(E : ℤ))
    (hc : x*Y = X*y) : x^2*E = X^2*D := by
  have hc' : (x : ℤ)*(Y : ℤ) = (X : ℤ)*(y : ℤ) := by exact_mod_cast hc
  have h := congrArg (fun z : ℤ => z^2) hc'
  have ht : (x : ℤ)^2*(E : ℤ) = (X : ℤ)^2*(D : ℤ) := by
    linear_combination (m : ℤ)*h - (x : ℤ)^2*he + (X : ℤ)^2*hd
  exact_mod_cast ht

private theorem coprime_norms {m : ℕ} (hm : 2 ≤ m) :
    Nat.Coprime (m-1) (2*m-1) := by
  rw [show 2*m-1=1+2*(m-1) by omega,
    Nat.coprime_add_mul_right_right]
  simp

/-- Positive, distinct admissible norm vectors are independent. The arithmetic
input is the restriction to the two norms and to one residue class, not
squarefreeness of the radicand. -/
theorem determinant_ne_zero {m x X y Y D E : ℕ}
    (hm : 2 ≤ m) (hx : 0 < x) (hX : 0 < X) (hy : 0 < y) (hY : 0 < Y)
    (hres : x % m = m-1) (hRes : X % m = m-1)
    (hd : (m : ℤ)*(y : ℤ)^2 = (x : ℤ)^2+(D : ℤ))
    (he : (m : ℤ)*(Y : ℤ)^2 = (X : ℤ)^2+(E : ℤ))
    (hD : D = m-1 ∨ D = 2*m-1) (hE : E = m-1 ∨ E = 2*m-1)
    (hneq : x ≠ X) : x*Y ≠ X*y := by
  intro hcross
  have hnorm := cross_norm hd he hcross
  have hDpos : 0 < D := by rcases hD with h|h <;> omega
  by_cases hDE : D=E
  · rw [← hDE] at hnorm
    have hxx := mul_right_cancel₀ hDpos.ne' hnorm
    exact hneq (by nlinarith)
  let g := Nat.gcd X x
  let a := X/g
  let b := x/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right X hx
  have ha : a*g=X := Nat.div_mul_cancel (Nat.gcd_dvd_left X x)
  have hb : b*g=x := Nat.div_mul_cancel (Nat.gcd_dvd_right X x)
  have hap : 0 < a := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz,zero_mul] at ha
    exact hX.ne' ha.symm
  have hbp : 0 < b := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz,zero_mul] at hb
    exact hx.ne' hb.symm
  have hab : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg
  have hp : b^2*E = a^2*D := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hg.ne')
    calc
      (b^2*E)*g^2 = (b*g)^2*E := by ring
      _ = (a*g)^2*D := by rw [ha,hb,hnorm]
      _ = _ := by ring
  have hDEc : Nat.Coprime D E := by
    rcases hD with hD|hD <;> rcases hE with hE|hE
    · exact (hDE (hD.trans hE.symm)).elim
    · rw [hD,hE]; exact coprime_norms hm
    · rw [hD,hE]; exact (coprime_norms hm).symm
    · exact (hDE (hD.trans hE.symm)).elim
  have hc : Nat.Coprime (a^2) (b^2) := hab.pow _ _
  have bD : b^2 ∣ D := hc.symm.dvd_of_dvd_mul_left (by rw [← hp]; exact dvd_mul_right _ _)
  have D_b : D ∣ b^2 := hDEc.dvd_of_dvd_mul_right (by rw [hp]; exact dvd_mul_left _ _)
  have aE : a^2 ∣ E := hc.dvd_of_dvd_mul_left (by rw [hp]; exact dvd_mul_right _ _)
  have E_a : E ∣ a^2 := hDEc.symm.dvd_of_dvd_mul_right (by rw [← hp]; exact dvd_mul_left _ _)
  have H1 := Nat.dvd_antisymm bD D_b
  have H2 := Nat.dvd_antisymm aE E_a
  have hmax : m*m > 2*m-1 := by
    have h := Nat.mul_le_mul_left m hm
    omega
  have hb_lt : b<m := by
    apply lt_of_not_ge
    intro hh
    have h := Nat.mul_le_mul hh hh
    rw [← pow_two b,H1] at h
    rcases hD with hD|hD <;> omega
  have ha_lt : a<m := by
    apply lt_of_not_ge
    intro hh
    have h := Nat.mul_le_mul hh hh
    rw [← pow_two a,H2] at h
    rcases hE with hE|hE <;> omega
  have hcmod : (a*(m-1)) % m = (b*(m-1)) % m := by
    calc
      (a*(m-1)) % m = (a*x)%m := by
        rw [Nat.mul_mod a (m-1), Nat.mul_mod a x, hres,
          Nat.mod_eq_of_lt (show m-1<m by omega)]
      _ = (b*X)%m := by rw [← ha,← hb]; ring
      _ = (b*(m-1))%m := by
        rw [Nat.mul_mod b X, Nat.mul_mod b (m-1), hRes,
          Nat.mod_eq_of_lt (show m-1<m by omega)]
  have hm' : 0 < m := by omega
  have mul_sub_mod (t : ℕ) (ht : 0 < t) (htm : t < m) :
      (t*(m-1))%m = m-t := by
    have hh : t*(m-1) = m*(t-1)+(m-t) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
      rw [mul_comm t m]
      have hp : m ≤ m*t := by simpa using Nat.mul_le_mul_left m (show 1 ≤ t by omega)
      omega
    rw [hh]
    simp [Nat.add_mod, Nat.mod_eq_of_lt (show m-t<m by omega)]
  rw [mul_sub_mod a hap ha_lt,mul_sub_mod b hbp hb_lt] at hcmod
  have hab' : a=b := by omega
  apply hneq
  rw [← ha,← hb,hab']

end A081097.Independence
