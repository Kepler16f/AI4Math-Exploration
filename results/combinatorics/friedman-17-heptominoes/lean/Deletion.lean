import Mathlib
import Assembly
import Lower

namespace F17.Deletion

open Relation

variable {X : Type*} [DecidableEq X]
variable {adj : X → X → Prop}

def IsConnected (A : Finset X) := ∃ r, Assembly.ConnectedTo A adj r

theorem connected_delete {P : Finset X} (h : IsConnected (adj := adj) P)
    (hc : 2 ≤ P.card) :
    ∃ Q, Q ⊆ P ∧ IsConnected (adj := adj) Q ∧ Q.card + 1 = P.card := by
  obtain ⟨r, hr⟩ := h
  suffices aux : ∀ {R : Finset X}, ReflTransGen (Assembly.AdjacentInsert P adj) {r} R →
      2 ≤ R.card → ∃ Q, Q ⊆ R ∧ IsConnected (adj := adj) Q ∧ Q.card + 1 = R.card by
    exact aux (Assembly.connectedTo_iff_adjacent_insertion.mp hr) hc
  intro R hp hcR
  cases hp with
  | refl => simp at hcR
  | @tail S _ hp hs =>
    obtain ⟨a, _, ha, b, hb, hab, e⟩ := hs
    subst R
    refine ⟨S, Finset.subset_insert _ _, ⟨r, ?_⟩, ?_⟩
    · exact Assembly.adjacent_insert_preserves_connected hp (Assembly.connectedTo_singleton adj r)
    · rw [Finset.card_insert_of_not_mem ha]

theorem distinguishing_lower_bound {motions : Equiv.Perm X → Prop} {F P : Finset X} {t : ℕ}
    (hid : motions (Equiv.refl X)) (hk : 3 ≤ P.card)
    (h : Lower.Distinguishes motions (IsConnected (adj := adj)) F P t) :
    2 ≤ t ∧ max (t * P.card) ((t+1) * (P.card-1)) ≤ F.card := by
  obtain ⟨Q, hsub, hconn, hcard⟩ := connected_delete h.target_admissible (by omega)
  exact ⟨Lower.multiplicity_ge_two hid h hk hsub hconn hcard,
    Lower.area_bound h hsub hconn hcard (by omega)⟩

#print axioms connected_delete
#print axioms distinguishing_lower_bound

end F17.Deletion
