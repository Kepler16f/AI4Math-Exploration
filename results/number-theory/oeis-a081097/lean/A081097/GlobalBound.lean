import A081097.Sequence
import A081097.OrbitBoundBridge
import Mathlib.Data.Set.Card

namespace A081097.Sequence

open Orbits OrbitBoundBridge

theorem SeedList.card_eq_finite_seed_card {m : ℕ} (hm : 2 ≤ m) {u : Coord}
    (S : SeedList m u) : S.r = (seeds_finite hm u).toFinset.card := by
  classical
  let f (i : Fin S.r) : ↥{a : Coord | Seed m u a} := ⟨S.seed i,S.good i⟩
  have hI : Function.Injective f := by
    intro i j h
    apply S.sorted.injective
    exact congrArg (fun c : ↥{a : Coord | Seed m u a} => emb m c.val) h
  have hS : Function.Surjective f := by
    intro a
    obtain ⟨i,hi⟩ := S.all a.val a.property
    exact ⟨i,Subtype.ext hi⟩
  have hC := Nat.card_congr (Equiv.ofBijective f ⟨hI,hS⟩)
  calc
    S.r = Nat.card (Fin S.r) := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    _ = Nat.card ↥{a : Coord | Seed m u a} := hC
    _ = (seeds_finite hm u).toFinset.card := by
      rw [Set.Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ (seeds_finite hm u)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem small_raw_bound : ∀ m : Fin 54, 2 ≤ m.val →
    (∀ t : Fin 54, t.val*t.val ≠ m.val) →
    2*rawOrbitBound m.val+1 ≤ m.val ∨ m.val=2 ∨ m.val=5 ∨ m.val=13 := by
  decide

theorem small_model_count {m : ℕ} (hm : 2 ≤ m) (hsmall : m < 54)
    (hns : ∀ q : ℕ, m ≠ q^2) (M : FloorModel m)
    (hgen : ∀ v : Coord, unitCongr m v → 1 ≤ emb m v →
      ∃ k, iterate m M.unit k ⟨1,0⟩ = v)
    (h2 : m≠2) (h5 : m≠5) (h13 : m≠13) : 2*M.S.r+1 ≤ m := by
  have h := small_raw_bound ⟨m,hsmall⟩ hm (by
    intro t H
    exact hns t.val (by rw [pow_two]; exact H.symm))
  change 2*rawOrbitBound m+1 ≤ m ∨ m=2 ∨ m=5 ∨ m=13 at h
  have hb := seed_card_le_rawOrbitBound hm M.unit_valid M.unit_gt hgen
  rw [← M.S.card_eq_finite_seed_card hm] at hb
  rcases h with h|h|h|h
  · omega
  · exact (h2 h).elim
  · exact (h5 h).elim
  · exact (h13 h).elim

theorem small_affine_model_count {m : ℕ} (hm : 2 ≤ m) (hsmall : m < 54)
    (hns : ∀ q : ℕ, m ≠ q^2) (M : FloorModel m)
    (hgen : ∀ v : Coord, unitCongr m v → 1 ≤ emb m v →
      ∃ k, iterate m M.unit k ⟨1,0⟩ = v)
    (h5 : m≠5) (h13 : m≠13) : 2*M.S.r ≤ m := by
  have h := small_raw_bound ⟨m,hsmall⟩ hm (by
    intro t H
    exact hns t.val (by rw [pow_two]; exact H.symm))
  change 2*rawOrbitBound m+1 ≤ m ∨ m=2 ∨ m=5 ∨ m=13 at h
  have hb := seed_card_le_rawOrbitBound hm M.unit_valid M.unit_gt hgen
  rw [← M.S.card_eq_finite_seed_card hm] at hb
  rcases h with h|h|h|h
  · omega
  · have h₂ : m = 2 := h
    have hraw : rawOrbitBound 2 = 1 := by decide
    rw [(congrArg rawOrbitBound h₂).trans hraw] at hb
    omega
  · exact (h5 h).elim
  · exact (h13 h).elim

/-- For every remaining parameter, it suffices to finish the universal
large-parameter bound for the explicit modular label count. -/
theorem nonexception_model_count_of_large_raw
    (hlarge : ∀ m, 54 ≤ m → 2*rawOrbitBound m+1 ≤ m)
    {m : ℕ} (hm : 2 ≤ m) (hns : ∀ q : ℕ, m ≠ q^2)
    (h2 : m≠2) (h5 : m≠5) (h13 : m≠13) :
    ∃ M : FloorModel m, 2*M.S.r + 1 ≤ m := by
  obtain ⟨M,hgen⟩ := exists_least_floorModel hm hns
  refine ⟨M,?_⟩
  by_cases hs : m<54
  · exact small_model_count hm hs hns M hgen h2 h5 h13
  · have hN := hlarge m (by omega)
    have hB := seed_card_le_rawOrbitBound hm M.unit_valid M.unit_gt hgen
    rw [← M.S.card_eq_finite_seed_card hm] at hB
    omega



/-- The affine-order bound includes the edge parameter m = 2. -/
theorem nonexception_affine_model_count_of_large_raw
    (hlarge : ∀ m, 54 ≤ m → 2*rawOrbitBound m+1 ≤ m)
    {m : ℕ} (hm : 2 ≤ m) (hns : ∀ q : ℕ, m ≠ q^2)
    (h5 : m≠5) (h13 : m≠13) :
    ∃ M : FloorModel m, 2*M.S.r ≤ m := by
  obtain ⟨M,hgen⟩ := exists_least_floorModel hm hns
  refine ⟨M,?_⟩
  by_cases hs : m<54
  · exact small_affine_model_count hm hs hns M hgen h5 h13
  · have hN := hlarge m (by omega)
    have hB := seed_card_le_rawOrbitBound hm M.unit_valid M.unit_gt hgen
    rw [← M.S.card_eq_finite_seed_card hm] at hB
    omega



end A081097.Sequence
