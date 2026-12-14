import Lower
import Bounded31

namespace Rank31
open Finset

/-- For finite families the finite-family and set-of-edges hit predicates coincide. -/
theorem hits_finset_iff {α : Type} [DecidableEq α] {F : Finset (Finset α)} {T : Finset α} :
    Hits T (↑F : Set (Finset α)) ↔ Rank31Lower.Hits F T := by
  constructor
  · intro h E hE
    obtain ⟨x, hx⟩ := h E hE
    exact ⟨x, (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩
  · intro h E hE
    obtain ⟨x, hx, hxE⟩ := h E hE
    exact ⟨x, mem_inter.mpr ⟨hx, hxE⟩⟩

/-- The explicit Erdős–Hajnal–Tuza example in the ambient language of the upper bound. -/
def eht31 : Set (Finset (Rank31Lower.Vertex 16 20)) :=
  ↑(Rank31Lower.family 16 11 20)

/-- The full rank-31 local condition allows a family with transversal number exactly six.
    This lower bound uses no computational or structural hypothesis. -/
theorem rank31_lower_original :
    Uniform eht31 ∧ FullLocal eht31 ∧
    (∃ T : Finset (Rank31Lower.Vertex 16 20), T.card = 6 ∧ Hits T eht31) ∧
    (∀ T : Finset (Rank31Lower.Vertex 16 20), T.card ≤ 5 → ¬ Hits T eht31) := by
  obtain ⟨hu,hl,⟨T,hT,hit⟩,hmin⟩ := Rank31Lower.lower
  unfold eht31
  refine ⟨hu, ?_, ⟨T,hT,hits_finset_iff.mpr hit⟩, ?_⟩
  · intro S hS hn hb
    exact hl S (fun {E} he ↦ hS E he) hn hb
  · intro S hs hhit
    have := hmin S (hits_finset_iff.mp hhit)
    omega

end Rank31

#print axioms Rank31.rank31_lower_original

