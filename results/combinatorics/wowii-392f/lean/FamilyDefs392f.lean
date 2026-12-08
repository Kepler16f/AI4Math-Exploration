import Wow392d
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.FinCases

namespace Wow392f.Family
open SimpleGraph Finset
open scoped BigOperators
open Wow392d

abbrev Vertex (k : ℕ) := (Fin k × Fin 9) ⊕ Fin 4

def localEdges : List (Fin 9 × Fin 9) :=
  [(1,2),(1,3),(0,4),(2,4),(3,4),(0,5),(2,5),(3,5),(0,6),(6,7),(7,8),(8,1)]
def localAdj (x y : Fin 9) : Prop := (x,y) ∈ localEdges ∨ (y,x) ∈ localEdges
instance (x y : Fin 9) : Decidable (localAdj x y) := inferInstanceAs (Decidable (_ ∨ _))
abbrev Hub := (7 : Fin 9)

def adj {k : ℕ} : Vertex k → Vertex k → Prop
  | .inl (i,x), .inl (j,y) => i = j ∧ localAdj x y
  | .inl (_,x), .inr y => x = Hub ∧ y.val < 2
  | .inr x, .inl (_,y) => y = Hub ∧ x.val < 2
  | .inr x, .inr y => x.val + 2 = y.val ∨ y.val + 2 = x.val
instance {k : ℕ} : ∀ v w : Vertex k, Decidable (adj v w)
  | .inl (_, _), .inl (_, _) => inferInstanceAs (Decidable (_ ∧ _))
  | .inl (_, _), .inr _ => inferInstanceAs (Decidable (_ ∧ _))
  | .inr _, .inl (_, _) => inferInstanceAs (Decidable (_ ∧ _))
  | .inr _, .inr _ => inferInstanceAs (Decidable (_ ∨ _))

def graph (k : ℕ) : SimpleGraph (Vertex k) where
  Adj := adj
  symm := by
    intro v w h
    rcases v with ⟨i,x⟩ | x <;> rcases w with ⟨j,y⟩ | y
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h
    · exact h
    · exact h.symm
  loopless := by
    rintro (⟨i,x⟩ | x) h
    · exact (by decide : ∀ x : Fin 9, ¬ localAdj x x) x h.2
    · change x.val + 2 = x.val ∨ x.val + 2 = x.val at h
      omega

instance (k : ℕ) : DecidableRel (graph k).Adj := inferInstanceAs (DecidableRel adj)

abbrev block {k : ℕ} (i : Fin k) (x : Fin 9) : Vertex k := .inl (i,x)
abbrev aux {k : ℕ} (x : Fin 4) : Vertex k := .inr x

abbrev part {k : ℕ} (i : Fin k) : Fin 9 ↪ Vertex k :=
  ⟨block i, by intro a b h; exact (Prod.mk.inj (Sum.inl.inj h)).2⟩

end Wow392f.Family
