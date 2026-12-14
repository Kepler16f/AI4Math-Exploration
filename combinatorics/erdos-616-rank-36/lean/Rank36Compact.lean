import Rank36Base
import Mathlib.Data.Fintype.Basic

namespace Rank36
open Finset
variable {α : Type*} [DecidableEq α]

/-- A failure of finite hitting number is witnessed by a finite subfamily,
even if the ambient vertex type and the original family are infinite. -/
theorem finite_avoidance_witness (k : ℕ) (F : Set (Finset α))
    (h : ∀ T : Finset α, T.card ≤ k → ∃ E ∈ F, Disjoint E T) :
    ∃ S : Finset (Finset α), (∀ E ∈ S, E ∈ F) ∧
      ∀ T : Finset α, T.card ≤ k → ∃ E ∈ S, Disjoint E T := by
  classical
  induction k generalizing F with
  | zero =>
    obtain ⟨A, hA, _⟩ := h ∅ (by simp)
    refine ⟨{A}, ?_, ?_⟩
    · simpa
    · intro T ht
      have hz : T = ∅ := card_eq_zero.mp (by omega)
      exact ⟨A, by simp, by simp [hz]⟩
  | succ k ih =>
    obtain ⟨A, hA, _⟩ := h ∅ (by simp)
    have sub : ∀ x : α, ∃ S : Finset (Finset α),
        (∀ E ∈ S, E ∈ F ∧ x ∉ E) ∧
        ∀ T : Finset α, T.card ≤ k → ∃ E ∈ S, Disjoint E T := by
      intro x
      apply ih ({E | E ∈ F ∧ x ∉ E} : Set (Finset α))
      intro T ht
      obtain ⟨E, eF, he⟩ := h (insert x T) (by
        have := card_insert_le x T
        omega)
      refine ⟨E, ⟨eF, fun hx ↦ disjoint_left.mp he hx (by simp)⟩, ?_⟩
      exact disjoint_left.mpr fun y hy hyt ↦ disjoint_left.mp he hy (mem_insert_of_mem hyt)
    choose B hb using sub
    let S := insert A (A.biUnion B)
    refine ⟨S, ?_, ?_⟩
    · intro E he
      rcases mem_insert.mp he with rfl | h'
      · exact hA
      · obtain ⟨x, _, hx⟩ := mem_biUnion.mp h'
        exact (hb x).1 E hx |>.1
    · intro T ht
      by_cases hd : Disjoint A T
      · exact ⟨A, mem_insert_self _ _, hd⟩
      · obtain ⟨x, hxA, hxT⟩ := not_disjoint_iff.mp hd
        obtain ⟨E, eB, he⟩ := (hb x).2 (T.erase x) (by
          have hc := card_erase_of_mem hxT
          omega)
        refine ⟨E, mem_insert_of_mem (mem_biUnion.mpr ⟨x,hxA,eB⟩), ?_⟩
        apply disjoint_left.mpr
        intro y hy hyT
        by_cases hxy : y = x
        · subst y; exact ((hb x).1 E eB).2 hy
        · exact disjoint_left.mp he hy (mem_erase.mpr ⟨hxy, hyT⟩)

theorem restrict_uniform {F : Set (Finset α)} (u : Uniform F)
    {S : Finset (Finset α)} (sub : ∀ E ∈ S, E ∈ F) : Uniform (↑S : Set (Finset α)) :=
  fun E eS ↦ u E (sub E eS)

theorem restrict_local {F : Set (Finset α)} (l : Local F)
    {S : Finset (Finset α)} (sub : ∀ E ∈ S, E ∈ F) : Local (↑S : Set (Finset α)) :=
  fun T tS ne h₁ h₂ ↦ l T (fun E he ↦ sub E (tS E he)) ne h₁ h₂

end Rank36
