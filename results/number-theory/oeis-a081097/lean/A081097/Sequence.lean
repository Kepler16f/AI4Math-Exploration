import A081097.Floor
import A081097.Orbits
import A081097.Windows
import A081097.Assembly

namespace A081097.Sequence

open Orbits

/-- A sorted finite list of all positive orbit representatives. -/
structure SeedList (m : ℕ) (u : Coord) where
  r : ℕ
  pos : 0 < r
  seed : Fin r → Coord
  sorted : StrictMono (fun i => emb m (seed i))
  good : ∀ i, Seed m u (seed i)
  all : ∀ a, Seed m u a → ∃ i, seed i = a

theorem exists_seedList {m : ℕ} (hm : 2 ≤ m) {u : Coord}
    (hu : unitCongr m u) (he : 1 < emb m u) : Nonempty (SeedList m u) := by
  classical
  let S := (seeds_finite hm u).toFinset
  let E := S.image (emb m)
  obtain ⟨a, ha⟩ := seeds_nonempty hm hu he
  have hS (b : Coord) : b ∈ S ↔ Seed m u b := by simp [S]
  have hE : E.Nonempty := ⟨emb m a, Finset.mem_image.mpr ⟨a,(hS a).mpr ha,rfl⟩⟩
  let B := E.orderEmbOfFin (rfl : E.card = E.card)
  have H (i : Fin E.card) : ∃ z, Seed m u z ∧ emb m z = B i := by
    have hi := E.orderEmbOfFin_mem (rfl : E.card = E.card) i
    obtain ⟨z,hz,h⟩ := Finset.mem_image.mp hi
    exact ⟨z,(hS z).mp hz,h⟩
  choose z hz h using H
  refine ⟨⟨E.card,Finset.card_pos.mpr hE,z,?_,hz,?_⟩⟩
  · intro i j hij
    simpa only [h] using B.strictMono hij
  · intro b hb
    have hl : emb m b ∈ Set.range B := by
      change emb m b ∈ Set.range (E.orderEmbOfFin (rfl : E.card = E.card))
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_image.mpr ⟨b,(hS b).mpr hb,rfl⟩
    obtain ⟨i, hi⟩ := hl
    refine ⟨i, ?_⟩
    have hzpos := (cutoff_iff hm (hz i).1).1 (hz i).2.1
    have hbpos := (cutoff_iff hm hb.1).1 hb.2.1
    have heq : emb m (z i) = emb m b := (h i).trans hi
    have hX : (z i).x = b.x := by
      rcases lt_trichotomy (z i).x b.x with ht | ht | ht
      · have H := emb_mono_of_x_lt hm (hz i).1 hb.1 hzpos ht
        rw [heq] at H
        exact (lt_irrefl _ H).elim
      · exact ht
      · have H := emb_mono_of_x_lt hm hb.1 (hz i).1 hbpos ht
        rw [heq] at H
        exact (lt_irrefl _ H).elim
    exact eq_of_x_eq hm (hz i).1 hb.1 hzpos hX

def SeedList.points {m u} (S : SeedList m u) (j : ℕ) : Coord :=
  iterate m u (j / S.r) (S.seed ⟨j % S.r, Nat.mod_lt _ S.pos⟩)

theorem SeedList.points_shift {m u} (S : SeedList m u) (j : ℕ) :
    S.points (j+S.r) = mul m u (S.points j) := by
  simp [SeedList.points,Nat.add_div_right _ S.pos,iterate]

theorem SeedList.points_admissible {m u} (S : SeedList m u) (hu : unitCongr m u)
    (he : 1 < emb m u) (j : ℕ) : admissible m (S.points j) :=
  iterate_preserves hu (by linarith) _ (S.good _).1

theorem SeedList.points_x_pos {m u} (S : SeedList m u) (hm : 2 ≤ m) (hu : unitCongr m u)
    (he : 1 < emb m u) (j : ℕ) : 0 < (S.points j).x := by
  apply (cutoff_iff hm (S.points_admissible hu he j)).1
  have H := (shell_of_seed he (S.good ⟨j%S.r,Nat.mod_lt _ S.pos⟩) (j/S.r)).1
  have hpow : 1 ≤ emb m u ^ (j/S.r) := one_le_pow₀ he.le
  have hlow : cutoff m ≤ cutoff m * emb m u ^ (j/S.r) := by
    simpa using mul_le_mul_of_nonneg_left hpow (cutoff_nonneg m)
  exact hlow.trans_lt H

theorem SeedList.points_sorted {m u} (S : SeedList m u) (hm : 2 ≤ m) (hu : unitCongr m u)
    (he : 1 < emb m u) : StrictMono (fun j => (S.points j).x) := by
  have hh := Windows.interleave_strictMonoRight S.pos S.sorted (cutoff_pos hm) he
    (fun i => (S.good i).2)
  have hreal : StrictMono (fun j => emb m (S.points j)) := by
    have heq : (fun j => emb m (S.points j)) =
        Windows.interleave S.r S.pos (fun i => emb m (S.seed i)) (emb m u) := by
      funext j
      unfold SeedList.points Windows.interleave
      rw [iterate_emb, _root_.mul_comm]
    rw [heq]
    exact hh
  intro i j hij
  exact (emb_lt_iff_x_lt hm (S.points_admissible hu he i) (S.points_admissible hu he j)
    (S.points_x_pos hm hu he i) (S.points_x_pos hm hu he j)).1 (hreal hij)

theorem SeedList.points_all {m u} (S : SeedList m u) (hm : 2 ≤ m) (hu : unitCongr m u)
    (he : 1 < emb m u) {a : Coord} (ha : admissible m a) (hx : 0 < a.x) :
    ∃ j, S.points j = a := by
  obtain ⟨k,b,hb,hkb⟩ := reduce_to_seed hm hu he ha hx
  obtain ⟨i,hi⟩ := S.all b hb
  refine ⟨i.val + S.r*k, ?_⟩
  simpa [SeedList.points,Nat.add_mul_div_left _ _ S.pos,Nat.div_eq_of_lt i.isLt,
    Nat.add_mod,Nat.mod_eq_of_lt i.isLt,hi] using hkb

/-- Coordinate-to-index bridge using the actual positive integer solution set. -/
theorem index_of_point {m : ℕ} (hm : 2 ≤ m) {a : Coord}
    (ha : admissible m a) (hx : 0 < a.x) :
    ∃ n : ℕ, 0 < n ∧ a.x = (m : ℤ)*(n : ℤ)-1 ∧ FloorPellSol m n := by
  have hm' : (0 : ℤ) < (m : ℤ) := by exact_mod_cast (show 0 < m by omega)
  obtain ⟨q,hq⟩ := ha.2.1
  have hqpos : 0 < q := by
    by_contra hn
    have hh := mul_nonpos_of_nonneg_of_nonpos hm'.le (not_lt.mp hn)
    omega
  have hy := coord_y_pos hm ha hx
  have hN : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hqpos.le
  have hY : (a.y.toNat : ℤ) = a.y := Int.toNat_of_nonneg hy.le
  refine ⟨q.toNat, by omega, by rw [hN,hq], ?_⟩
  rcases ha.1 with h|h
  · refine ⟨a.y.toNat,1,Or.inl rfl,?_⟩
    simp only [hN,hY,← hq]; unfold norm at h; linarith only [h]
  · refine ⟨a.y.toNat,2,Or.inr rfl,?_⟩
    simp only [hN,hY,← hq]; unfold norm at h; linarith only [h]

theorem point_of_index {m n : ℕ} (hm : 2 ≤ m) (hn : 0 < n)
    (h : FloorPellSol m n) :
    ∃ a : Coord, admissible m a ∧ 0 < a.x ∧ a.x = (m : ℤ)*(n : ℤ)-1 := by
  obtain ⟨y,j,hj,h⟩ := h
  let a : Coord := ⟨(m : ℤ)*(n : ℤ)-1, y⟩
  have hmp : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hnp : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast (Nat.succ_le_of_lt hn)
  have hprod : (2 : ℤ) ≤ (m : ℤ)*(n : ℤ) := by
    simpa using (mul_le_mul hmp hnp (by norm_num : (0:ℤ) ≤ 1) (by omega : (0:ℤ) ≤ (m:ℤ)))
  have hxp : 0 < a.x := by dsimp [a]; omega
  refine ⟨a,⟨?_,⟨n,rfl⟩,?_⟩,hxp,rfl⟩
  · rcases hj with rfl|rfl
    · exact Or.inl (by simpa [norm,a] using h)
    · exact Or.inr (by simp only [norm, a]; linear_combination h)
  · change (0 : ℝ) < (a.x : ℝ) + Real.sqrt (m : ℝ) * (y : ℝ)
    have hp : (0 : ℝ) < (a.x : ℝ) := by exact_mod_cast hxp
    positivity

/-- Connects the positive floor solution set to a complete ordered
enumeration by Pell points. -/
structure FloorModel (m : ℕ) where
  unit : Coord
  unit_valid : unitCongr m unit
  unit_gt : 1 < emb m unit
  S : SeedList m unit
  a : ℕ → ℕ
  pos : ∀ j, 0 < a j
  sorted : StrictMono a
  range_eq : Set.range a = {n | 0 < n ∧ FloorSol m n}
  x_eq : ∀ j, (S.points j).x = (m : ℤ) * (a j : ℤ) - 1

/-- Any complete sorted list for an admissible unit gives the literal
increasing enumeration, irrespective of whether the unit is the least one. -/
theorem enumerate_floor_from_seedList {m : ℕ} (hm : 2 ≤ m)
    (hns : ∀ q : ℕ, m ≠ q^2) {u : Coord} (hu : unitCongr m u)
    (he : 1 < emb m u) (S : SeedList m u) :
    ∃ a : ℕ → ℕ, (∀ j, 0 < a j) ∧ StrictMono a ∧
      Set.range a = {n | 0 < n ∧ FloorSol m n} ∧
      ∀ j, (S.points j).x = (m : ℤ)*(a j : ℤ)-1 := by
  classical
  have H (j : ℕ) := index_of_point hm (S.points_admissible hu he j) (S.points_x_pos hm hu he j)
  choose a ha hx hP using H
  have hmp : (0 : ℤ) < (m : ℤ) := by exact_mod_cast (show 0 < m by omega)
  have hmono : StrictMono a := by
    intro i j hij
    have hxy := S.points_sorted hm hu he hij
    change (S.points i).x < (S.points j).x at hxy
    rw [hx i,hx j] at hxy
    by_contra h
    have hc : (a j : ℤ) ≤ (a i : ℤ) := by exact_mod_cast (not_lt.mp h)
    have hm := mul_le_mul_of_nonneg_left hc hmp.le
    exact (not_lt_of_ge (sub_le_sub_right hm 1)) hxy
  have hRange : Set.range a = {n | 0 < n ∧ FloorSol m n} := by
    ext n
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨ha j, (floor_iff_pell hm (ha j) hns).2 (hP j)⟩
    · rintro ⟨hn,hF⟩
      obtain ⟨P,h1,h2,h3⟩ := point_of_index hm hn ((floor_iff_pell hm hn hns).1 hF)
      obtain ⟨j,hj⟩ := S.points_all hm hu he h1 h2
      have hh := hx j
      rw [hj,h3] at hh
      have heq : (a j : ℤ) = (n : ℤ) := mul_left_cancel₀ hmp.ne' (by linarith)
      exact ⟨j,by exact_mod_cast heq⟩
  exact ⟨a,ha,hmono,hRange,hx⟩

theorem exists_least_floorModel {m : ℕ} (hm : 2 ≤ m)
    (hns : ∀ q : ℕ, m ≠ q^2) :
    ∃ M : FloorModel m, ∀ v : Coord, unitCongr m v → 1 ≤ emb m v →
      ∃ k, iterate m M.unit k ⟨1,0⟩ = v := by
  have hSquare : ¬ IsSquare (m : ℤ) := by
    rintro ⟨z,hz⟩
    apply hns z.natAbs
    have hh := congrArg Int.natAbs hz
    simpa [pow_two, Int.natAbs_mul] using hh
  obtain ⟨u,hu,he,hgen⟩ := exists_unit_generator hm hSquare
  obtain ⟨S⟩ := exists_seedList hm hu he
  obtain ⟨a,ha,hmono,hRange,hx⟩ := enumerate_floor_from_seedList hm hns hu he S
  exact ⟨⟨u,hu,he,S,a,ha,hmono,hRange,hx⟩,hgen⟩

theorem exists_floorModel {m : ℕ} (hm : 2 ≤ m)
    (hns : ∀ q : ℕ, m ≠ q^2) : Nonempty (FloorModel m) := by
  obtain ⟨M,_⟩ := exists_least_floorModel hm hns
  exact ⟨M⟩

theorem FloorModel.integer_stride {m : ℕ} (hm : 2 ≤ m) (M : FloorModel m) :
    ∃ b : ℤ, ∀ j, (M.a (j+M.S.r+M.S.r) : ℤ) =
      2*M.unit.x*(M.a (j+M.S.r) : ℤ) - (M.a j : ℤ) + b := by
  have hmp : (0 : ℤ) < (m : ℤ) := by exact_mod_cast (show 0 < m by omega)
  have hU : (m : ℤ) ∣ M.unit.x - 1 := by
    obtain ⟨c,hc⟩ := M.unit_valid.2
    exact ⟨c,by linarith⟩
  have hShift (j : ℕ) :
      ((M.S.points (j+M.S.r)).x,(M.S.points (j+M.S.r)).y) =
        Assembly.step (m : ℤ) M.unit.x M.unit.y ((M.S.points j).x,(M.S.points j).y) := by
    rw [M.S.points_shift]
    apply Prod.ext <;> simp [mul, Assembly.step] <;> ring
  exact Assembly.integral_affine_of_ordered_shift hmp.ne' M.unit_valid.1 hU
    (fun j => ((M.S.points j).x,(M.S.points j).y)) (fun j => (M.a j : ℤ)) hShift M.x_eq

theorem FloorModel.integer_affine_bounded {m : ℕ} (hm : 2 ≤ m) (M : FloorModel m)
    (hcount : 2*M.S.r ≤ m) :
    ∃ d p : ℕ, 0 < d ∧ d ≤ m ∧ 0 < p ∧ p ≤ m ∧
      Assembly.IntPeriodicAffine (fun j => (M.a j : ℤ)) d p := by
  obtain ⟨b,hb⟩ := M.integer_stride hm
  exact Assembly.int_period_and_lag_of_count _ (by omega) M.S.pos hcount M.unit.x b hb

/-- End-to-end positive floor enumeration and a constant affine stride.
The particular lag still depends on the number of orbit seeds. -/
theorem floor_sequence_integer_stride {m : ℕ} (hm : 2 ≤ m)
    (hns : ∀ q : ℕ, m ≠ q^2) :
    ∃ (a : ℕ → ℕ) (r : ℕ) (u b : ℤ),
      0 < r ∧ StrictMono a ∧ Set.range a = {n | 0 < n ∧ FloorSol m n} ∧
      ∀ j, (a (j+r+r) : ℤ) = 2*u*(a (j+r) : ℤ) - (a j : ℤ) + b := by
  obtain ⟨M⟩ := exists_floorModel hm hns
  obtain ⟨b,hb⟩ := M.integer_stride hm
  exact ⟨M.a,M.S.r,M.unit.x,b,M.S.pos,M.sorted,M.range_eq,hb⟩

end A081097.Sequence
