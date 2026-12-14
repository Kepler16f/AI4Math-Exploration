import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Tauto

open Finset
open scoped Classical

namespace Rank31
variable {α : Type*} [DecidableEq α]

def Star (F : Set (Finset α)) (C D : Finset α) (E : Fin 7 → Finset α) : Prop :=
  (∀ i, E i ∈ F) ∧ (∀ i, ((C ∩ D) ∩ E i).card = 1) ∧
    (∀ i j, i ≠ j → Disjoint ((C ∩ D) ∩ E i) ((C ∩ D) ∩ E j))

noncomputable def RepeatOn (B : Finset α) (E : Fin 7 → Finset α) : Finset α :=
  B.filter (fun x => ∃ i j, i ≠ j ∧ x ∈ E i ∧ x ∈ E j)

end Rank31
