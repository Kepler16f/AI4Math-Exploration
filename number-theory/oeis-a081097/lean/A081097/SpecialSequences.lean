import Mathlib.Data.List.GetD
import A081097.Sequence
import A081097.SpecialSeeds
import A081097.ExplicitOrders

namespace A081097.SpecialSequences

open Orbits Sequence SpecialSeeds

private def atSeed (s : List Cert.Pair) (i : Fin s.length) : Coord :=
  SpecialSeeds.coord (s.getD i.val (0,0))

private theorem iterate_pair (m : ℕ) (u a : Coord) (k : ℕ) :
    pair (iterate m u k a) =
      Nat.rec (pair a) (fun _ b => Cert.mul m (pair u) b) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [iterate]
    rw [← ih]
    rfl

private theorem table_matches_model {m : ℕ} (hm : 2 ≤ m) (hns : ∀ q : ℕ, m ≠ q^2)
    (u : Coord) (hu : unitCongr m u) (he : 1 < emb m u)
    (s : List Cert.Pair) (hr : 0 < s.length)
    (horder : ∀ i j : Fin s.length, i<j → (atSeed s i).x < (atSeed s j).x)
    (hgood : ∀ i : Fin s.length, Seed m u (atSeed s i))
    (hall : ∀ a : Coord, Seed m u a → pair a ∈ s) :
    ∃ M : FloorModel m, M.S.r = s.length ∧
      (fun j => (M.a j : ℤ)) = Cert.term m (pair u) s := by
  let S : SeedList m u := {
    r := s.length, pos := hr, seed := atSeed s
    sorted := by
      intro i j hij
      have hx := (cutoff_iff hm (hgood i).1).1 (hgood i).2.1
      exact emb_mono_of_x_lt hm (hgood i).1 (hgood j).1 hx (horder i j hij)
    good := hgood
    all := by
      intro a ha
      obtain ⟨i,hi,H⟩ := List.getElem_of_mem (hall a ha)
      refine ⟨⟨i,hi⟩,?_⟩
      unfold atSeed
      simp only [List.getD_eq_getElem _ _ hi,H]
      cases a
      rfl }
  obtain ⟨a,hpos,hmono,hRange,hx⟩ := enumerate_floor_from_seedList hm hns hu he S
  refine ⟨⟨u,hu,he,S,a,hpos,hmono,hRange,hx⟩,rfl,?_⟩
  funext j
  have hV : pair (S.points j) = Cert.vector m (pair u) s (Int.ofNat j) := by
    rw [Cert.vector_nat]
    unfold SeedList.points
    dsimp only [S]
    rw [iterate_pair]
    rfl
  have mne : (m : ℤ) ≠ 0 := by exact_mod_cast (show m≠0 by omega)
  have ht : (m : ℤ) * Cert.term m (pair u) s j =
      (Cert.vector m (pair u) s (Int.ofNat j)).1+1 := by
    apply Cert.term_x_relation m _ s hr
    · obtain ⟨c,hc⟩ := hu.2
      change (m : ℤ) ∣ u.x - 1
      exact ⟨c,by linarith⟩
    · intro i
      obtain ⟨d,hd⟩ := (hgood i).1.2.1
      have hseed : (s.getD i.val (0,0)).1 = (atSeed s i).x := rfl
      rw [hseed]
      exact ⟨d,by linarith⟩
  apply mul_left_cancel₀ mne
  rw [ht,← hV]
  change (m : ℤ)*(a j : ℤ) = (S.points j).x+1
  rw [hx]
  ring

theorem isNotSquare2 : ∀ q : ℕ, 2 ≠ q^2 := by
  intro q H
  have h : q < 3 := by nlinarith
  interval_cases q <;> norm_num at H

theorem isNotSquare5 : ∀ q : ℕ, 5 ≠ q^2 := by
  intro q H
  have h : q < 3 := by nlinarith
  interval_cases q <;> norm_num at H

theorem isNotSquare13 : ∀ q : ℕ, 13 ≠ q^2 := by
  intro q H
  have h : q < 4 := by nlinarith
  interval_cases q <;> norm_num at H

private theorem atSeed_mem (s : List Cert.Pair) (i : Fin s.length) :
    pair (atSeed s i) ∈ s := by
  change s.getD i.val (0,0) ∈ s
  rw [List.getD_eq_getElem _ _ i.isLt]
  exact List.getElem_mem _

theorem literal_model_seq2 :
    ∃ M : FloorModel 2, M.S.r = 1 ∧
      (fun j => (M.a j : ℤ)) = Cert.seq2 := by
  apply table_matches_model (by decide) isNotSquare2 unit2 unit2_valid unit2_gt Cert.seed2
    (by decide) (by decide)
  · intro i
    exact (seed2_iff _).2 ((show ∀ i : Fin Cert.seed2.length, atSeed Cert.seed2 i = ⟨1,1⟩ by decide) i)
  · intro a H
    obtain rfl := (seed2_iff a).1 H
    decide

theorem literal_model_seq5 :
    ∃ M : FloorModel 5, M.S.r = 4 ∧
      (fun j => (M.a j : ℤ)) = Cert.seq5 := by
  apply table_matches_model (by decide) isNotSquare5 unit5 unit5_valid unit5_gt Cert.seed5
    (by decide) (by decide)
  · intro i
    exact (seed5_iff _).2 (atSeed_mem _ i)
  · intro a H
    exact (seed5_iff a).1 H

theorem literal_model_seq13 :
    ∃ M : FloorModel 13, M.S.r = 7 ∧
      (fun j => (M.a j : ℤ)) = Cert.seq13 := by
  apply table_matches_model (by decide) isNotSquare13 unit13 unit13_valid unit13_gt Cert.seed13
    (by decide) (by decide)
  · intro i
    exact (seed13_iff _).2 (atSeed_mem _ i)
  · intro a H
    exact (seed13_iff a).1 H

theorem literal_seq2 :
    ∃ a : ℕ → ℕ, StrictMono a ∧ Set.range a = {n | 0 < n ∧ FloorSol 2 n} ∧
      (fun j => (a j : ℤ)) = Cert.seq2 := by
  obtain ⟨M,_,h⟩ := literal_model_seq2
  exact ⟨M.a,M.sorted,M.range_eq,h⟩

theorem literal_seq5 :
    ∃ a : ℕ → ℕ, StrictMono a ∧ Set.range a = {n | 0 < n ∧ FloorSol 5 n} ∧
      (fun j => (a j : ℤ)) = Cert.seq5 := by
  obtain ⟨M,_,h⟩ := literal_model_seq5
  exact ⟨M.a,M.sorted,M.range_eq,h⟩

theorem literal_seq13 :
    ∃ a : ℕ → ℕ, StrictMono a ∧ Set.range a = {n | 0 < n ∧ FloorSol 13 n} ∧
      (fun j => (a j : ℤ)) = Cert.seq13 := by
  obtain ⟨M,_,h⟩ := literal_model_seq13
  exact ⟨M.a,M.sorted,M.range_eq,h⟩

theorem literal_seq2_min_orders (a : ℕ → ℕ) (hs : StrictMono a)
    (h : Set.range a = {n | 0 < n ∧ FloorSol 2 n}) :
    Cert.ExactOrders (fun j => (a j : ℤ)) 2 3 := by
  obtain ⟨b,hb,hbr,hb2⟩ := literal_seq2
  rw [Windows.equal_of_strictMono_of_range_eq hs hb (h.trans hbr.symm),hb2]
  exact Cert.seq2_min_orders

theorem literal_seq5_min_orders (a : ℕ → ℕ) (hs : StrictMono a)
    (h : Set.range a = {n | 0 < n ∧ FloorSol 5 n}) :
    Cert.ExactOrders (fun j => (a j : ℤ)) 8 9 := by
  obtain ⟨b,hb,hbr,hb2⟩ := literal_seq5
  rw [Windows.equal_of_strictMono_of_range_eq hs hb (h.trans hbr.symm),hb2]
  exact Cert.seq5_min_orders

theorem literal_seq13_min_orders (a : ℕ → ℕ) (hs : StrictMono a)
    (h : Set.range a = {n | 0 < n ∧ FloorSol 13 n}) :
    Cert.ExactOrders (fun j => (a j : ℤ)) 14 15 := by
  obtain ⟨b,hb,hbr,hb2⟩ := literal_seq13
  rw [Windows.equal_of_strictMono_of_range_eq hs hb (h.trans hbr.symm),hb2]
  exact Cert.seq13_min_orders

end A081097.SpecialSequences
