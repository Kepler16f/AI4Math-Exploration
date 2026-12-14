import Rank36Base
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Minimum pair in a putative rank-36 counterexample

The multiplicity inequality comes from Stone's minimum-pair geometry, §1.
Rather than choosing a smallest empty subfamily, we raise the putative
uniform pair lower bound successively from 15 to 22, 29 and 36. At each
step we need only a cover of the current *pair* by blocks of size seven.
-/

namespace Rank36
open Finset
variable {α : Type*} [DecidableEq α]

private def deg (S : Finset (Finset α)) (x : α) := (S.filter (fun A => x ∈ A)).card

private theorem sum_degree (S : Finset (Finset α)) (g : α → ℕ) :
    ∑ x ∈ S.biUnion id, deg S x * g x = ∑ A ∈ S, ∑ x ∈ A, g x := by
  have hde : ∀ x, deg S x * g x = ∑ A ∈ S, if x ∈ A then g x else 0 := by
    intro x
    rw [← sum_filter, sum_const]
    simp [deg]
  simp_rw [hde]
  rw [sum_comm]
  refine sum_congr rfl (fun A ha => ?_)
  rw [← sum_filter]
  have he : (S.biUnion id).filter (fun x => x ∈ A) = A := by
    ext x
    exact ⟨fun h => (mem_filter.mp h).2, fun hx =>
      mem_filter.mpr ⟨mem_biUnion.mpr ⟨A,ha,hx⟩,hx⟩⟩
  rw [he]

private theorem sum_degree_edge (S : Finset (Finset α)) (A : Finset α) :
    ∑ x ∈ A, deg S x = ∑ B ∈ S, (A ∩ B).card := by
  have hd : ∀ x, deg S x = ∑ B ∈ S, if x ∈ B then (1 : ℕ) else 0 := by
    intro x
    simp [deg, sum_boole]
  simp_rw [hd]
  rw [sum_comm]
  refine sum_congr rfl (fun B _ => ?_)
  have he : A.filter (fun x => x ∈ B) = A ∩ B := by ext; simp
  rw [sum_boole, he]
  simp

private theorem degree_bound {d n : ℕ} (hl : 1 ≤ d) (hu : d < n) :
    d * d + (n - 1) ≤ d * n := by
  have h : d * d + (d + (n - d - 1)) ≤ d * (d + (n - d - 1) + 1) := by
    have haux := Nat.mul_le_mul_right (n - d - 1) hl
    rw [Nat.one_mul] at haux
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega
  rw [show d + (n - d - 1) = n - 1 by omega, show n - 1 + 1 = n by omega] at h
  exact h

private theorem cancel_degree_bound {n l u : ℕ} (hn : 1 < n)
    (h : n * (36 + (n - 1) * l) + u * (n - 1) ≤ n * 36 * n) :
    u + n * l ≤ n * 36 := by
  have H : (u + n * l) * (n - 1) + n * 36 ≤ n * 36 * (n - 1) + n * 36 := by
    calc
      _ = n * (36 + (n - 1) * l) + u * (n - 1) := by ring
      _ ≤ n * 36 * n := h
      _ = _ := by rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_right H) (by omega)

theorem union_degree_bound (S : Finset (Finset α)) (l : ℕ)
    (hU : ∀ A ∈ S, A.card = 36)
    (hP : ∀ A ∈ S, ∀ B ∈ S, l ≤ (A ∩ B).card)
    (hne : S.Nonempty) (hempty : ¬ ∃ x, ∀ A ∈ S, x ∈ A) :
    (S.biUnion id).card + S.card * l ≤ S.card * 36 := by
  have hlim : ∀ x ∈ S.biUnion id, 1 ≤ deg S x ∧ deg S x < S.card := by
    intro x hx
    obtain ⟨A,ha,hxa⟩ := mem_biUnion.mp hx
    constructor
    · exact card_pos.mpr ⟨A,mem_filter.mpr ⟨ha,hxa⟩⟩
    · by_contra! bad
      have he := eq_of_subset_of_card_le (filter_subset (fun B => x ∈ B) S) bad
      exact hempty ⟨x, fun B hb => (mem_filter.mp (he.symm ▸ hb :
        B ∈ S.filter (fun B => x ∈ B))).2⟩
  have hn : 1 < S.card := by
    obtain ⟨A,ha⟩ := hne
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card from by rw [hU A ha]; decide)
    have ht := hlim x (mem_biUnion.mpr ⟨A,ha,hx⟩)
    omega
  have hdeg : ∑ x ∈ S.biUnion id, deg S x = S.card * 36 := by
    have hh := sum_degree S (fun _ => 1)
    have hcard : ∑ A ∈ S, A.card = S.card * 36 := by
      calc
        _ = ∑ _ ∈ S, 36 := sum_congr rfl hU
        _ = _ := by simp
    simpa [hcard] using hh
  have upper := sum_le_sum (s := S.biUnion id) fun x hx =>
    degree_bound (hlim x hx).1 (hlim x hx).2
  rw [sum_add_distrib, sum_degree, sum_const, nsmul_eq_mul, Nat.cast_id, ← sum_mul, hdeg] at upper
  have row : ∀ A ∈ S, 36 + (S.card - 1) * l ≤ ∑ x ∈ A, deg S x := by
    intro A ha
    rw [sum_degree_edge, ← sum_erase_add S (fun B => (A ∩ B).card) ha,
      inter_self, hU A ha]
    have hh := sum_le_sum (s := S.erase A) (fun B hb => hP A ha B (mem_of_mem_erase hb))
    rw [sum_const, nsmul_eq_mul, Nat.cast_id, card_erase_of_mem ha] at hh
    omega
  have lower := sum_le_sum (s := S) row
  rw [sum_const, nsmul_eq_mul, Nat.cast_id] at lower
  exact cancel_degree_bound hn ((Nat.add_le_add_right lower _).trans upper)


/-- Any set of at most 7k points can be covered by the complements of
at most k edges. -/
theorem avoid_blocks {F : Set (Finset α)} (hA : Avoids F)
    (k : ℕ) (P : Finset α) (hP : P.card ≤ 7 * k) :
    ∃ T : Finset (Finset α), (∀ E ∈ T, E ∈ F) ∧ T.card ≤ k ∧
      ∀ x ∈ P, ∃ E ∈ T, x ∉ E := by
  induction k generalizing P with
  | zero =>
    have hp : P = ∅ := card_eq_zero.mp (by omega)
    exact ⟨∅, by simp, by simp, by simp [hp]⟩
  | succ k ih =>
    obtain ⟨X,hX,hc⟩ := exists_subset_card_eq (s := P) (n := min 7 P.card) (by omega)
    obtain ⟨G,hG,hd⟩ := hA X (by omega)
    have hs := card_sdiff_add_card_eq_card hX
    obtain ⟨T,hF,hT,ht⟩ := ih (P \ X) (by omega)
    refine ⟨insert G T, ?_, ?_, ?_⟩
    · intro E he
      rcases mem_insert.mp he with rfl | h
      · exact hG
      · exact hF _ h
    · have := card_insert_le G T
      omega
    · intro x hx
      by_cases h : x ∈ X
      · exact ⟨G,mem_insert_self _ _,disjoint_left.mp hd.symm h⟩
      obtain ⟨E,he,hE⟩ := ht x (mem_sdiff.mpr ⟨hx,h⟩)
      exact ⟨E,mem_insert_of_mem he,hE⟩

private theorem raise_pair {F : Set (Finset α)} (hU : Uniform F) (hL : Local F)
    (hA : Avoids F) (l k : ℕ) (hk : k + 2 ≤ 7)
    (hb : (k + 2) * (36 - l) ≤ 105)
    (hP : ∀ A ∈ F, ∀ B ∈ F, l ≤ (A ∩ B).card) :
    ∀ A ∈ F, ∀ B ∈ F, 7 * k + 1 ≤ (A ∩ B).card := by
  intro A ha B hbF
  by_contra! low
  obtain ⟨T,ht,htc,havoid⟩ := avoid_blocks hA k (A ∩ B) (by omega)
  let S := insert A (insert B T)
  have hS : ∀ E ∈ S, E ∈ F := by
    intro E he
    rcases mem_insert.mp he with rfl | h
    · exact ha
    rcases mem_insert.mp h with rfl | h'
    · exact hbF
    · exact ht _ h'
  have hsize : S.card ≤ k + 2 := by
    have h1 := card_insert_le A (insert B T)
    have h2 := card_insert_le B T
    unfold S
    omega
  have hne : S.Nonempty := ⟨A, mem_insert_self _ _⟩
  have hempty : ¬ ∃ x, ∀ E ∈ S, x ∈ E := by
    rintro ⟨x,h⟩
    have hx : x ∈ A ∩ B :=
      mem_inter.mpr ⟨h A (mem_insert_self _ _),h B (mem_insert_of_mem (mem_insert_self _ _))⟩
    obtain ⟨G,hG,hxG⟩ := havoid x hx
    exact hxG (h G (mem_insert_of_mem (mem_insert_of_mem hG)))
  have hbound := union_degree_bound S l (fun E he => hU _ (hS E he))
    (fun E he G hg => hP _ (hS E he) _ (hS G hg)) hne hempty
  have hcard : (S.biUnion id).card ≤ 105 := by
    have hv := Nat.mul_le_mul_right (36 - l) hsize
    have h := Nat.mul_sub S.card 36 l
    omega
  exact hempty (hL S hS hne (hsize.trans hk) hcard)

/-- No restriction on the size of the family or ambient vertex type. -/
theorem minimum_pair {F : Set (Finset α)} (hU : Uniform F) (hL : Local F) (hA : Avoids F) :
    ∃ A ∈ F, ∃ B ∈ F, (A ∩ B).card = 8 := by
  by_contra! neg
  have lo : ∀ A ∈ F, ∀ B ∈ F, 15 ≤ (A ∩ B).card := by
    intro A ha B hb
    have hab := pair_ge hU hL hA ha hb
    by_contra! hlt
    obtain ⟨X,hX,hc⟩ := exists_subset_card_eq (s := A ∩ B) (n := 7) (by omega)
    obtain ⟨C,hC,hCX⟩ := hA X hc.le
    have hh : (A ∩ (B ∩ C)).card + 7 ≤ (A ∩ B).card := by
      have hs : (A ∩ (B ∩ C)) ∪ X ⊆ A ∩ B := by
        rw [← inter_assoc]
        exact union_subset inter_subset_left hX
      have hd : Disjoint (A ∩ (B ∩ C)) X :=
        disjoint_left.mpr fun x hx => disjoint_left.mp hCX (mem_inter.mp (mem_inter.mp hx).2).2
      have hu := card_le_card hs
      rw [card_union_of_disjoint hd, hc] at hu
      exact hu
    have sm := small_triple hU hL hA ha hb hC (by omega)
    have ge := pair_ge hU hL hA ha hC
    exact neg A ha C hC (by omega)
  have p22 := raise_pair hU hL hA 15 3 (by decide) (by decide) lo
  have p29 := raise_pair hU hL hA 22 4 (by decide) (by decide) p22
  have p36 := raise_pair hU hL hA 29 5 (by decide) (by decide) p29
  obtain ⟨A,ha,_⟩ := hA ∅ (by simp)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card from by rw [hU A ha]; decide)
  obtain ⟨B,hb,hbx⟩ := hA {x} (by simp)
  have he : A ∩ B = A := eq_of_subset_of_card_le inter_subset_left (by
    rw [hU A ha]
    exact p36 A ha B hb)
  exact disjoint_left.mp hbx (mem_inter.mp (show x ∈ A ∩ B by rw [he]; exact hx)).2 (by simp)

end Rank36
#print axioms Rank36.union_degree_bound
#print axioms Rank36.minimum_pair
