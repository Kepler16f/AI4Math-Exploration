import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Card
import Lean.Elab.Tactic.Omega

/-!
  Exact finite lattice definitions, not a numerical abstraction.
  Parameters w and h are one less than physical width and height.
  Congruence is not needed for the counting theorem: only equal area.
-/

namespace FriedmanBalance

open Finset
open scoped BigOperators

abbrev Cell (w h : ℕ) := Fin (w+1) × Fin (h+1)

/-- A disjoint cover by numbered tiles of the same area. -/
structure Partition (w h n A : ℕ) where
  owner : Cell w h → Fin n
  card_tile : ∀ i, (univ.filter (fun p => owner p = i)).card = A

def sideAdj {w h : ℕ} (p q : Cell w h) : Prop :=
  (p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) ∨
  (p.2 = q.2 ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val))

variable {w h n A : ℕ}

noncomputable def neighbors (T : Partition w h n A) (i : Fin n) : Finset (Fin n) := by
  classical
  exact univ.filter (fun j => i ≠ j ∧
    ∃ p q : Cell w h, T.owner p = i ∧ T.owner q = j ∧ sideAdj p q)

noncomputable def degree (T : Partition w h n A) (i : Fin n) : ℕ :=
  (neighbors T i).card

/-- The exact support and uniform positive multiplicity of the degree histogram. -/
structure Balanced (T : Partition w h n A) (S : Finset ℕ) (m : ℕ) : Prop where
  hm : 0 < m
  support : ∀ i, degree T i ∈ S
  fiber : ∀ d ∈ S, (univ.filter (fun i => degree T i = d)).card = m

theorem partition_area (T : Partition w h n A) : (w+1)*(h+1) = n*A := by
  have H := Finset.card_eq_sum_card_fiberwise
    (s := (univ : Finset (Cell w h))) (t := (univ : Finset (Fin n)))
    (f := T.owner) (by intro x _; exact mem_univ _)
  simp only [card_univ, Fintype.card_prod, Fintype.card_fin] at H
  rw [H, Finset.sum_const_nat (fun i _ => T.card_tile i)]
  simp

theorem balanced_tile_count (T : Partition w h n A) (S : Finset ℕ) (m : ℕ)
    (B : Balanced T S m) : n = S.card*m := by
  have H := Finset.card_eq_sum_card_fiberwise
    (s := (univ : Finset (Fin n))) (t := S)
    (f := degree T) (by intro x _; exact B.support x)
  simpa only [card_univ, Fintype.card_fin, Finset.sum_const_nat B.fiber] using H

theorem balanced_area (T : Partition w h n A) (S : Finset ℕ) (m : ℕ)
    (B : Balanced T S m) : (w+1)*(h+1) = A*S.card*m := by
  rw [partition_area T, balanced_tile_count T S m B]
  ac_rfl

/-- An oriented exterior unit edge. Two edges at a corner are distinct even
    if they are incident to the same cell. -/
abbrev Exterior (w h : ℕ) := (Fin 2 × Fin (w+1)) ⊕ (Fin 2 × Fin (h+1))

def boundaryCell (w h : ℕ) : Exterior w h → Cell w h
  | .inl (side, x) => (x, if side.val = 0 then 0 else Fin.last h)
  | .inr (side, y) => (if side.val = 0 then 0 else Fin.last w, y)

def exteriorOwner (T : Partition w h n A) (e : Exterior w h) : Fin n :=
  T.owner (boundaryCell w h e)

def exteriorEdges (T : Partition w h n A) (i : Fin n) : Finset (Exterior w h) :=
  univ.filter (fun e => exteriorOwner T e = i)

theorem exterior_card (w h : ℕ) :
    Fintype.card (Exterior w h) = 2*((w+1)+(h+1)) := by
  simp only [Exterior, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

theorem boundary_budget (T : Partition w h n A) (S : Finset ℕ) (m d b : ℕ)
    (B : Balanced T S m) (hd : d ∈ S)
    (halo : ∀ i, degree T i = d → b ≤ (exteriorEdges T i).card) :
    b*m ≤ 2*((w+1)+(h+1)) := by
  let D := (univ : Finset (Fin n)).filter (fun i => degree T i = d)
  have hD : D.card = m := B.fiber d hd
  have sumLB : ∑ _i ∈ D, b ≤ ∑ i ∈ D, (exteriorEdges T i).card := by
    exact Finset.sum_le_sum (fun i hi => halo i (mem_filter.mp hi).2)
  have sumID := Finset.sum_card_fiberwise_eq_card_filter
    (univ : Finset (Exterior w h)) D (exteriorOwner T)
  change (∑ i ∈ D, (exteriorEdges T i).card) = _ at sumID
  rw [sumID] at sumLB
  have total := (Finset.univ.filter (fun e => exteriorOwner T e ∈ D)).card_le_univ
  rw [exterior_card] at total
  rw [Finset.sum_const_nat (m := b) (by intros; rfl), hD] at sumLB
  rw [Nat.mul_comm b m]
  exact sumLB.trans total

theorem boundary_width (T : Partition w h n A) (S : Finset ℕ) (m d b : ℕ)
    (B : Balanced T S m) (hd : d ∈ S)
    (halo : ∀ i, degree T i = d → b ≤ (exteriorEdges T i).card) :
    b * min (w+1) (h+1) ≤ 4*A*S.card := by
  have budget := boundary_budget T S m d b B hd halo
  have area := balanced_area T S m B
  let u := min (w+1) (h+1)
  let v := max (w+1) (h+1)
  have huv : u * v = (w+1)*(h+1) := by
    by_cases hh : w+1 ≤ h+1
    · simp [u, v, min_eq_left hh, max_eq_right hh]
    · have hh' : h+1 ≤ w+1 := by omega
      simp [u, v, min_eq_right hh', max_eq_left hh', Nat.mul_comm]
  have hv : 0 < v := by
    exact lt_of_lt_of_le (Nat.succ_pos w) (le_max_left _ _)
  have hsum : (w+1)+(h+1) ≤ 2*v := by
    have hwv : w+1 ≤ v := le_max_left _ _
    have hhv : h+1 ≤ v := le_max_right _ _
    omega
  have hmult : b*m ≤ 4*v := calc
    b*m ≤ 2*((w+1)+(h+1)) := budget
    _ ≤ 2*(2*v) := Nat.mul_le_mul_left 2 hsum
    _ = 4*v := by omega
  have H := Nat.mul_le_mul_left (A*S.card) hmult
  have hl : (A*S.card)*(b*m) = b*(u*v) := by
    rw [huv, area]
    ac_rfl
  have hr : (A*S.card)*(4*v) = (4*A*S.card)*v := by ac_rfl
  rw [hl, hr, ← Nat.mul_assoc b u v] at H
  exact Nat.le_of_mul_le_mul_right H hv

#print axioms partition_area
#print axioms balanced_area
#print axioms boundary_budget
#print axioms boundary_width

end FriedmanBalance

