import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith

/-!
# Rank 36: last-step contradiction for two projected shores

Eight rows on each side, seven incidences per row and four per row
pair, force at least 118 incidences of unordered row triples on each
side. The joint cap four per triple allows only 224 instead of 236.

Writing nᵢ for the number of columns of positive degree i, let
M = Σ nᵢ, Q = Σ (i−5)²nᵢ, Z = Σ i(i−5)²nᵢ. Then
Q + 280 = 25M and Z + 672 = 6T where T = Σ choose(i,3)nᵢ.
If T ≤ 117 then Z ≤ 30. The two inequalities 16n₁ ≤ Z and
2Q ≤ Z + 16n₁ force n₁ = 1, M = 12 and Q = 20. The remaining
degrees have squared deviations summing to 4 and deviations summing
to zero, so there are two 4's and two 6's. This forces Z = 36.
-/

namespace Rank36

open Finset

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

private theorem small_moments {M Q Z a : ℕ}
    (q : Q + 280 = 25*M) (z : Z ≤ 30)
    (u : 16*a ≤ Z) (v : 2*Q ≤ Z + 16*a) :
    M = 12 ∧ Q = 20 ∧ a = 1 := by omega

set_option maxHeartbeats 600000 in
private theorem degree_arithmetic {a b c d e f g h : ℕ}
    (h1 : a + 2*b + 3*c + 4*d + 5*e + 6*f + 7*g + 8*h = 56)
    (h2 : b + 3*c + 6*d + 10*e + 15*f + 21*g + 28*h = 112) :
    118 ≤ c + 4*d + 10*e + 20*f + 35*g + 56*h := by
  by_contra bad
  let M := a+b+c+d+e+f+g+h
  let Q := 16*a + 9*b + 4*c + d + f + 4*g + 9*h
  let Z := 16*a + 18*b + 12*c + 4*d + 6*f + 28*g + 72*h
  have q : Q + 280 = 25*M := by
    dsimp [Q, M]
    linarith only [h1, h2]
  have z : Z + 672 = 6 * (c + 4*d + 10*e + 20*f + 35*g + 56*h) := by
    dsimp [Z]
    linarith only [h1, h2]
  have zsmall : Z ≤ 30 := by linarith only [bad, z]
  have u : 16*a ≤ Z := by dsimp [Z]; omega
  have v : 2*Q ≤ Z + 16*a := by dsimp [Q,Z]; clear h1 h2 q bad z zsmall; omega
  obtain ⟨size, twenty, one⟩ := small_moments q zsmall u v
  clear bad z h2 q u v
  have four : 9*b + 4*c + d + f + 4*g + 9*h = 4 := by
    dsimp [Q] at twenty
    linarith only [twenty, one]
  have balance : d + 2*c = f + 2*g := by
    have hb : b = 0 := by clear h1 size zsmall; omega
    have hh : h = 0 := by clear h1 size zsmall; omega
    dsimp [M] at size
    linarith only [hb, hh, h1, size, one]
  clear h1 size twenty
  by_cases hc : c = 0 <;> by_cases hg : g = 0 <;> omega

/-- The row indices in which a point occurs. -/
def rowsAt (A : Fin 8 → Finset α) (x : α) : Finset (Fin 8) :=
  univ.filter fun i => x ∈ A i

/-- Common columns of the rows in s, counted inside the finite union. -/
def sharedCols (A : Fin 8 → Finset α) (s : Finset (Fin 8)) : Finset α :=
  (univ.biUnion A).filter fun x => s ⊆ rowsAt A x

private theorem contains_col (A : Fin 8 → Finset α) (i : Fin 8) {x : α}
    (h : x ∈ A i) : x ∈ univ.biUnion A :=
  mem_biUnion.mpr ⟨i, mem_univ _, h⟩

private theorem shared1 (A : Fin 8 → Finset α) (i : Fin 8) :
    sharedCols A {i} = A i := by
  ext x
  simp only [sharedCols, rowsAt, mem_filter, singleton_subset_iff,
    mem_univ, true_and]
  exact ⟨And.right, fun h => ⟨contains_col A i h, h⟩⟩

private theorem shared2 (A : Fin 8 → Finset α) (i j : Fin 8) :
    sharedCols A {i,j} = A i ∩ A j := by
  ext x
  simp only [sharedCols, rowsAt, mem_filter, insert_subset_iff, singleton_subset_iff,
    mem_inter, mem_univ, true_and]
  exact ⟨And.right, fun h => ⟨contains_col A i h.1, h⟩⟩

private theorem shared3 (A : Fin 8 → Finset α) (i j k : Fin 8) :
    sharedCols A {i,j,k} = (A i ∩ A j) ∩ A k := by
  ext x
  simp only [sharedCols, rowsAt, mem_filter, insert_subset_iff, singleton_subset_iff,
    mem_inter, mem_univ, true_and, and_assoc]
  exact ⟨And.right, fun h => ⟨contains_col A i h.1, h⟩⟩

/-- The number of columns of degree d. -/
def multiplicity (A : Fin 8 → Finset α) (d : ℕ) : ℕ :=
  ((univ.biUnion A).filter fun x => (rowsAt A x).card = d).card

/-- Double count pairs (set of k rows, column common to all k rows),
then group the columns by degree. -/
theorem shared_moment (A : Fin 8 → Finset α) (k : ℕ) :
    ∑ s ∈ powersetCard k univ, (sharedCols A s).card =
    ∑ d ∈ range 9, d.choose k * multiplicity A d := by
  have within : ∀ x ∈ univ.biUnion A, (rowsAt A x).card ∈ range 9 := by
    intro x _
    have h := card_le_univ (rowsAt A x)
    rw [Fintype.card_fin] at h
    exact mem_range.mpr (Nat.lt_succ_of_le h)
  calc
    _ = ∑ s ∈ powersetCard k univ, ∑ x ∈ univ.biUnion A,
          if s ⊆ rowsAt A x then (1 : ℕ) else 0 := by
        simp only [sharedCols, sum_boole, Nat.cast_id]
    _ = ∑ x ∈ univ.biUnion A, (rowsAt A x).card.choose k := by
        rw [sum_comm]
        refine sum_congr rfl ?_
        intro x _
        have heq : (powersetCard k univ).filter (fun s => s ⊆ rowsAt A x) =
            powersetCard k (rowsAt A x) := by
          ext s
          simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
          exact and_comm
        rw [sum_boole, Nat.cast_id, heq, card_powersetCard]
    _ = ∑ d ∈ range 9, ∑ x ∈ univ.biUnion A with (rowsAt A x).card = d,
          (rowsAt A x).card.choose k :=
        (sum_fiberwise_of_maps_to (g := fun x => (rowsAt A x).card)
          within (fun x => (rowsAt A x).card.choose k)).symm
    _ = _ := by
        refine sum_congr rfl ?_
        intro d _
        rw [sum_eq_card_nsmul (b := d.choose k) (fun x hx => by
          rw [(mem_filter.mp hx).2]), nsmul_eq_mul, Nat.mul_comm]
        rfl

/-- Triple incidences on one shore total at least 118. The stronger
integer bound, rather than 112 plus non-equality, costs no additional
geometric hypotheses. -/
theorem shore_lower (A : Fin 8 → Finset α)
    (a : ∀ i, (A i).card = 7)
    (pa : ∀ i j, i ≠ j → (A i ∩ A j).card = 4) :
    118 ≤ ∑ s ∈ powersetCard 3 univ, (sharedCols A s).card := by
  have h1 : ∑ s ∈ powersetCard 1 univ, (sharedCols A s).card = 56 := by
    rw [sum_eq_card_nsmul (b := 7) (fun s hs => by
      obtain ⟨i, rfl⟩ := card_eq_one.mp (mem_powersetCard.mp hs).2
      rw [shared1, a]), card_powersetCard, card_univ, Fintype.card_fin]
    decide
  have h2 : ∑ s ∈ powersetCard 2 univ, (sharedCols A s).card = 112 := by
    rw [sum_eq_card_nsmul (b := 4) (fun s hs => by
      obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hs).2
      rw [shared2, pa i j hij]), card_powersetCard, card_univ, Fintype.card_fin]
    decide
  rw [shared_moment] at h1 h2 ⊢
  simp only [sum_range_succ, sum_range_zero, Nat.choose, Nat.zero_add,
    Nat.add_zero, Nat.zero_mul, Nat.one_mul] at h1 h2 ⊢
  exact degree_arithmetic h1 h2

/-- Exclusion of the final (4,4)-only projected configuration. -/
theorem close (A : Fin 8 → Finset α) (B : Fin 8 → Finset β)
    (a : ∀ i, (A i).card = 7) (b : ∀ i, (B i).card = 7)
    (pa : ∀ i j, i ≠ j → (A i ∩ A j).card = 4)
    (pb : ∀ i j, i ≠ j → (B i ∩ B j).card = 4)
    (t : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      ((A i ∩ A j) ∩ A k).card + ((B i ∩ B j) ∩ B k).card ≤ 4) : False := by
  have cap : (∑ s ∈ powersetCard 3 univ,
      ((sharedCols A s).card + (sharedCols B s).card)) ≤ 224 := by
    calc
      _ ≤ ∑ _s ∈ powersetCard 3 (univ : Finset (Fin 8)), (4 : ℕ) := by
        refine sum_le_sum ?_
        intro s hs
        obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := card_eq_three.mp (mem_powersetCard.mp hs).2
        rw [shared3, shared3]
        exact t i j k hij hik hjk
      _ = 224 := by
        rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin]
        decide
  rw [sum_add_distrib] at cap
  have la := shore_lower A a pa
  have lb := shore_lower B b pb
  omega

end Rank36

#print axioms Rank36.shore_lower
#print axioms Rank36.close
