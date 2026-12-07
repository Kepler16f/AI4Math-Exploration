import A081097.Sequence
import A081097.Independence
import A081097.Phases

namespace A081097.Sequence

open Orbits

private theorem floor_point_data {m : ℕ} (hm : 2 ≤ m) (M : FloorModel m) (j : ℕ) :
    let P := M.S.points j
    0 < P.x ∧ 0 < P.y ∧
    P.x.toNat % m = m-1 ∧
    ∃ D : ℕ, (D = m-1 ∨ D = 2*m-1) ∧
      (m : ℤ)*(P.y.toNat : ℤ)^2 = (P.x.toNat : ℤ)^2+(D : ℤ) := by
  let P := M.S.points j
  have ha := M.S.points_admissible M.unit_valid M.unit_gt j
  have hp := M.S.points_x_pos hm M.unit_valid M.unit_gt j
  have hy := coord_y_pos hm ha hp
  have hxC : (P.x.toNat : ℤ) = P.x := Int.toNat_of_nonneg hp.le
  have hyC : (P.y.toNat : ℤ) = P.y := Int.toNat_of_nonneg hy.le
  have hn : 1 ≤ M.a j := M.pos j
  have hrel : P.x.toNat+1 = m*M.a j := by
    have H : (P.x.toNat : ℤ)+1 = (m : ℤ)*(M.a j : ℤ) := by
      rw [hxC,M.x_eq]; ring
    exact_mod_cast H
  have hx : P.x.toNat = (M.a j-1)*m+(m-1) := by
    have h := Nat.mul_le_mul_right m hn
    rw [Nat.sub_mul,_root_.one_mul]
    rw [mul_comm m (M.a j)] at hrel
    omega
  have hmod : P.x.toNat % m = m-1 := by
    rw [hx,Nat.add_mod]
    simp [Nat.mod_eq_of_lt (show m-1<m by omega)]
  refine ⟨hp,hy,hmod,?_⟩
  have hm₁ : ((m-1 : ℕ) : ℤ) = (m:ℤ)-1 := Nat.cast_sub (by omega)
  have hm₂ : ((2*m-1 : ℕ) : ℤ) = 2*(m:ℤ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2*m)]; push_cast; ring
  rcases ha.1 with h|h
  · refine ⟨m-1,Or.inl rfl,?_⟩
    rw [hxC,hyC,hm₁]
    unfold norm at h
    linarith only [h]
  · refine ⟨2*m-1,Or.inr rfl,?_⟩
    rw [hxC,hyC,hm₂]
    unfold norm at h
    linarith only [h]

theorem floor_points_determinant {m : ℕ} (hm : 2 ≤ m) (M : FloorModel m) (j : ℕ) :
    (M.S.points (j+1)).x*(M.S.points j).y -
    (M.S.points (j+1)).y*(M.S.points j).x ≠ 0 := by
  obtain ⟨hp,hq,hres,D,hD,hNorm⟩ := floor_point_data hm M (j+1)
  obtain ⟨hP,hQ,hRes,E,hE,hNorm'⟩ := floor_point_data hm M j
  have hb := M.S.points_sorted hm M.unit_valid M.unit_gt (show j<j+1 by omega)
  change (M.S.points j).x < (M.S.points (j+1)).x at hb
  have neq : (M.S.points (j+1)).x.toNat ≠ (M.S.points j).x.toNat := by
    intro he
    have F := congrArg (fun z : ℕ => (z : ℤ)) he
    simp only [Int.toNat_of_nonneg hp.le, Int.toNat_of_nonneg hP.le] at F
    exact (ne_of_gt hb) F
  have hd := Independence.determinant_ne_zero hm
    (by omega) (by omega)
    (by omega) (by omega)
    hres hRes hNorm hNorm' hD hE neq
  intro hh
  apply hd
  have h : ((M.S.points (j+1)).x.toNat : ℤ)*((M.S.points j).y.toNat : ℤ) =
      ((M.S.points j).x.toNat : ℤ)*((M.S.points (j+1)).y.toNat : ℤ) := by
    simp only [Int.toNat_of_nonneg hp.le, Int.toNat_of_nonneg hP.le,
      Int.toNat_of_nonneg hq.le,Int.toNat_of_nonneg hQ.le]
    rw [mul_comm (M.S.points j).x]
    exact sub_eq_zero.mp hh
  exact_mod_cast h

/-- From the literal floor equation to a periodic rational affine recurrence
with exactly the two previous inputs. The coefficient phase is the starting
index of the three-term window, in zero-based indexing. -/
theorem floor_periodic_rational_affine_two {m : ℕ} (hm : 2 ≤ m)
    (hns : ∀ q : ℕ, m ≠ q^2) :
    ∃ (a : ℕ → ℕ) (r : ℕ) (A B C : ℕ → ℚ),
      0 < r ∧ StrictMono a ∧ Set.range a = {n | 0 < n ∧ FloorSol m n} ∧
      ∀ k, (a (k+2) : ℚ) =
        A (k%r)*(a (k+1) : ℚ) + B (k%r)*(a k : ℚ) + C (k%r) := by
  obtain ⟨M⟩ := exists_floorModel hm hns
  have hmQ : (m : ℚ) ≠ 0 := by positivity
  have hU : (M.unit.x : ℚ)^2 - (m : ℚ)*(M.unit.y : ℚ)^2=1 := by
    have h := M.unit_valid.1
    unfold norm at h
    exact_mod_cast h
  have hA (n : ℕ) : (M.a n : ℚ) = ((M.S.points n).x + 1 : ℚ) / (m : ℚ) := by
    apply (eq_div_iff hmQ).2
    have h : ((M.S.points n).x : ℚ) = (m : ℚ)*(M.a n : ℚ)-1 := by exact_mod_cast M.x_eq n
    rw [h]
    ring
  have hX (n : ℕ) : ((M.S.points (n+M.S.r)).x : ℚ) =
      (M.unit.x : ℚ)*((M.S.points n).x : ℚ)+(m : ℚ)*(M.unit.y : ℚ)*((M.S.points n).y : ℚ) := by
    rw [M.S.points_shift]
    simp only [mul,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  have hY (n : ℕ) : ((M.S.points (n+M.S.r)).y : ℚ) =
      (M.unit.y : ℚ)*((M.S.points n).x : ℚ)+(M.unit.x : ℚ)*((M.S.points n).y : ℚ) := by
    rw [M.S.points_shift]
    simp only [mul,Int.cast_add,Int.cast_mul]
    ring
  have hD (k : ℕ) : ((M.S.points (k+1)).x : ℚ)*((M.S.points k).y : ℚ) -
      ((M.S.points (k+1)).y : ℚ)*((M.S.points k).x : ℚ) ≠ 0 := by
    exact_mod_cast floor_points_determinant hm M k
  obtain ⟨A,B,C,h⟩ := Phases.rational_lag_two_of_pell_shift hU hA hX hY hD
  exact ⟨M.a,M.S.r,A,B,C,M.S.pos,M.sorted,M.range_eq,h⟩

/-- The literal sorted floor sequence is modeled by two exponentially
changing coordinates. The same model also rules out an eventual periodic
affine recurrence of lag one, even over the reals. -/
theorem FloorModel.real_phase_and_no_lag_one {m : ℕ} (hm : 2 ≤ m) (M : FloorModel m) :
    Nonempty (Phases.ExponentialPhases (fun j => (M.a j : ℝ)) M.S.r (emb m M.unit)) ∧
    ∀ (p : ℕ), 0 < p → ∀ (A B : ℕ → ℝ) (N : ℕ),
      ¬(∀ j, N ≤ j → (M.a j : ℝ) =
        A (j % p)*(M.a (j-1) : ℝ) + B (j % p)) := by
  let X : ℕ → ℝ := fun j => ((M.S.points j).x : ℝ)
  let Y : ℕ → ℝ := fun j => ((M.S.points j).y : ℝ)
  have hmR : (m : ℝ) ≠ 0 := by positivity
  have hS : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (by positivity)
  have hS0 : Real.sqrt (m : ℝ) ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : (2:ℕ) ≠ 0)] at hS
    exact hmR hS.symm
  have hU : (M.unit.x : ℝ)^2 - (m : ℝ)*(M.unit.y : ℝ)^2=1 := by
    have h := M.unit_valid.1
    unfold norm at h
    exact_mod_cast h
  have hA (n : ℕ) : (M.a n : ℝ) = (X n + 1) / (m : ℝ) := by
    apply (eq_div_iff hmR).2
    have h : X n = (m : ℝ)*(M.a n : ℝ)-1 := by
      dsimp [X]
      exact_mod_cast M.x_eq n
    rw [h]
    ring
  have hX (n : ℕ) : X (n+M.S.r) =
      (M.unit.x : ℝ)*X n+(m : ℝ)*(M.unit.y : ℝ)*Y n := by
    dsimp [X,Y]
    rw [M.S.points_shift]
    simp only [mul,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  have hY (n : ℕ) : Y (n+M.S.r) =
      (M.unit.y : ℝ)*X n+(M.unit.x : ℝ)*Y n := by
    dsimp [X,Y]
    rw [M.S.points_shift]
    simp only [mul,Int.cast_add,Int.cast_mul]
    ring
  have hD : X 1 * Y (1-1) - Y 1 * X (1-1) ≠ 0 := by
    dsimp [X,Y]
    exact_mod_cast floor_points_determinant hm M 0
  refine ⟨⟨Phases.exponential_of_pell_shift hmR hS hU hA hX hY⟩,?_⟩
  intro p hp A B N
  exact Phases.no_lag_one_of_pell_shift M.S.pos M.unit_gt hmR hS0 hS hU
    hA hX hY 1 (by decide) hD hp A B N

theorem floor_sequence_no_periodic_lag_one {m : ℕ} (hm : 2 ≤ m)
    (hns : ∀ q : ℕ, m ≠ q^2) (a : ℕ → ℕ) (hs : StrictMono a)
    (hrange : Set.range a = {n | 0 < n ∧ FloorSol m n})
    (p : ℕ) (hp : 0 < p) (A B : ℕ → ℝ) (N : ℕ) :
    ¬(∀ j, N ≤ j → (a j : ℝ) = A (j%p)*(a (j-1) : ℝ)+B (j%p)) := by
  obtain ⟨M⟩ := exists_floorModel hm hns
  have hEq := Windows.equal_of_strictMono_of_range_eq hs M.sorted (hrange.trans M.range_eq.symm)
  rw [hEq]
  exact (M.real_phase_and_no_lag_one hm).2 p hp A B N

end A081097.Sequence
