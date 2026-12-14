import Original31

/-!
# The actual optimal natural number t(31)

The definition below does not assume the six-point upper bound, even for
existence. The trivial universal upper bound 31 follows by taking one edge.
Only the step reducing the upper bound to six needs the external hypothesis.
-/
namespace Rank31
open Finset
open scoped Classical

/-- No bound on the size of the vertex type or the family. -/
def Bound31 (t : ℕ) : Prop :=
  ∀ {α : Type} [DecidableEq α] {F : Set (Finset α)},
    Uniform F → GroundLocal F → ∃ T : Finset α, T.card ≤ t ∧ Hits T F

theorem bound31_exists : ∃ t : ℕ, Bound31 t := by
  refine ⟨31, ?_⟩
  intro α inst F hu hl
  by_cases he : F.Nonempty
  · obtain ⟨E,hE⟩ := he
    refine ⟨E,(hu E hE).le,?_⟩
    intro B hB
    have loc : Local F := fullLocal_implies_local (groundLocal_iff_fullLocal.mp hl)
    simpa using common₃ hu loc hE hB hB
  · refine ⟨∅,by simp,?_⟩
    intro B hB
    exact (he ⟨B,hB⟩).elim

/-- The best integer valid for every hypergraph in the original problem. -/
noncomputable def t31 : ℕ := Nat.find bound31_exists

theorem t31_isLeast : IsLeast {t : ℕ | Bound31 t} t31 :=
  ⟨Nat.find_spec bound31_exists, fun _ h => Nat.find_min' bound31_exists h⟩

theorem t31_ge_six : 6 ≤ t31 := by
  obtain ⟨hu,hl,_,hno⟩ := rank31_ground_lower
  have h : Bound31 t31 := t31_isLeast.1
  obtain ⟨T,ht,hh⟩ := h hu hl
  by_contra! hsmall
  exact hno T (by omega) hh

/-- The conditional exact value; the only external input is StoneReduction. -/
theorem t31_eq_six (stone : ∀ (α : Type) [DecidableEq α], StoneReduction α) :
    t31 = 6 := by
  apply Nat.le_antisymm _ t31_ge_six
  apply t31_isLeast.2
  intro α inst F hu hl
  exact rank31_ground_upper (stone α) hu hl

end Rank31

#print axioms Rank31.t31_isLeast
#print axioms Rank31.t31_ge_six
#print axioms Rank31.t31_eq_six

