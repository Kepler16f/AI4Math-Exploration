import Star
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Union

/-!
# The opposite-star argument in rank 31

The seven disjoint traces of the companion edges on a new intersection
necessarily partition it into singletons. No hypothesis bounds the number
of ground points. No certificate or foreign code is read here.
-/

namespace Rank31
open Finset

variable {α : Type*} [DecidableEq α]

/-- A numerical packing obstruction for seven disjoint traces. -/
theorem sevenTracePacking (S : Finset α) (T : Fin 7 → Finset α)
    (lo : 7 ≤ S.card) (hi : S.card ≤ 31)
    (sub : ∀ i, T i ⊆ S)
    (dis : ∀ i j, i ≠ j → Disjoint (T i) (T j))
    (bound : ∀ i, min 7 (S.card - 6) ≤ (T i).card) :
    S.card = 7 ∧ (∀ i, (T i).card = 1) ∧ univ.biUnion T = S := by
  have hd : (↑(univ : Finset (Fin 7)) : Set (Fin 7)).PairwiseDisjoint T := by
    intro i _ j _ hij
    exact dis i j hij
  have hsub : univ.biUnion T ⊆ S := biUnion_subset.mpr (fun i _ => sub i)
  have hl : (∑ i, (T i).card) ≤ S.card := by
    rw [← card_biUnion hd]
    exact card_le_card hsub
  have lower : 7 * min 7 (S.card - 6) ≤ ∑ i, (T i).card := by
    have h := sum_le_sum (s := univ) (fun i _ => bound i)
    simpa using h
  have eq : S.card = 7 := by omega
  have h1 : ∀ i, 1 ≤ (T i).card := by
    intro i
    have := bound i
    omega
  have one : ∀ i, (T i).card = 1 := by
    intro i
    by_contra bad
    have gt : 1 < (T i).card := by have := h1 i; omega
    have hh : (∑ _ : Fin 7, 1 : ℕ) < ∑ j, (T j).card :=
      sum_lt_sum (fun j _ => h1 j) ⟨i, mem_univ _, gt⟩
    simp at hh
    omega
  refine ⟨eq, one, eq_of_subset_of_card_le hsub ?_⟩
  rw [card_biUnion hd]
  omega

/-- Avoiding the repeated points forces the old seven edges to form a
second star. The small-triple hypothesis is only used for traces with at
most six points. -/
theorem oppositeStar {F : Set (Finset α)} {R G : Finset α} {E : Fin 7 → Finset α}
    (hE : ∀ i, E i ∈ F)
    (hR : R.card = 31)
    (hav : Disjoint (RepeatOn R E) G)
    (lower : 7 ≤ (R ∩ G).card)
    (lowerE : ∀ i, 7 ≤ (R ∩ E i).card)
    (small : ∀ i, ((R ∩ G) ∩ E i).card ≤ 6 →
      (R ∩ G).card + (R ∩ E i).card ≤ 13 + ((R ∩ G) ∩ E i).card) :
    (R ∩ G).card = 7 ∧ Star F R G E := by
  let T (i : Fin 7) := (R ∩ G) ∩ E i
  have hd : ∀ i j, i ≠ j → Disjoint (T i) (T j) := by
    intro i j hij
    refine disjoint_left.mpr ?_
    intro x hi hj
    obtain ⟨hx, hxi⟩ := mem_inter.mp hi
    obtain ⟨hxR, hxG⟩ := mem_inter.mp hx
    have hxj := (mem_inter.mp hj).2
    exact disjoint_left.mp hav
      (mem_filter.mpr ⟨hxR, i, j, hij, hxi, hxj⟩) hxG
  have hu : (R ∩ G).card ≤ 31 :=
    (card_le_card inter_subset_left).trans hR.le
  have hbound : ∀ i, min 7 ((R ∩ G).card - 6) ≤ (T i).card := by
    intro i
    dsimp [T]
    have h1 := lowerE i
    have h2 := small i
    omega
  obtain ⟨size, one, _⟩ :=
    sevenTracePacking (R ∩ G) T lower hu (fun _ => inter_subset_left) hd hbound
  exact ⟨size, hE, one, hd⟩

/-- Assembly at the interface between the analytic argument, the original
local hypothesis, and the supplied geometric reductions. -/
theorem finish (F : Set (Finset α))
    (width : ∀ R ∈ F, R.card = 31)
    (avoid : ∀ S : Finset α, S.card ≤ 6 → ∃ G ∈ F, Disjoint S G)
    (pairs : ∀ R ∈ F, ∀ G ∈ F, 7 ≤ (R ∩ G).card)
    (small : ∀ R ∈ F, ∀ G ∈ F, ∀ T ∈ F, ((R ∩ G) ∩ T).card ≤ 6 →
      (R ∩ G).card + (R ∩ T).card ≤ 13 + ((R ∩ G) ∩ T).card)
    (thin : ∃ R ∈ F, ∃ E : Fin 7 → Finset α,
      (∀ i, E i ∈ F) ∧ (RepeatOn R E).card ≤ 6)
    (thick : ∀ {R G : Finset α} {E : Fin 7 → Finset α}, R ∈ F → G ∈ F →
      (R ∩ G).card = 7 → Star F R G E → 8 ≤ (RepeatOn R E).card) :
    False := by
  obtain ⟨R, hR, E, hE, hthin⟩ := thin
  obtain ⟨G, hG, hav⟩ := avoid _ hthin
  obtain ⟨seven, star⟩ := oppositeStar hE (width R hR) hav (pairs R hR G hG)
    (fun i => pairs R hR (E i) (hE i)) (fun i => small R hR G hG (E i) (hE i))
  have hthick := thick hR hG seven star
  omega

end Rank31

#print axioms Rank31.sevenTracePacking
#print axioms Rank31.oppositeStar
#print axioms Rank31.finish
