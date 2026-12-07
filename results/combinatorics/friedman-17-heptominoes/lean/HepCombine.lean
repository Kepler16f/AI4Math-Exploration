import HepReservoir
import HepCatalog
import HepWitness

namespace F17.HepCombine

open Friedman17.Witness
open HepReservoir
open HepAssembly
open HepCatalog

abbrev direct := Friedman17.HepWitness.records

def HasBoundedFrame (P : Shape) (B : ℕ) : Prop :=
  ∃ F : Shape, ∃ n : ℕ, 0 < n ∧ F.card ≤ B ∧ Distinguishing F P n

theorem bounded_transport {P Q : Shape} {B : ℕ} (h : Congruent P Q)
    (hp : HasBoundedFrame P B) : HasBoundedFrame Q B := by
  obtain ⟨F,n,hn,hB,hD⟩ := hp
  exact ⟨F,n,hn,hB,distinguishing_transport h hD⟩

theorem direct_bound :
    direct.all (fun r => decide (0 < r.count ∧ r.frame.card ≤ 5621)) = true := by
  native_decide

theorem direct_hasFrame {r : Record} (hr : r ∈ direct) : HasBoundedFrame r.target 5621 :=
  let h := of_decide_eq_true (List.all_eq_true.mp direct_bound r hr)
  ⟨r.frame,r.count,h.1,h.2,(Friedman17.HepWitness.all_records_verified r hr).2.2⟩

def directKeys : List (Finset Shape) := direct.map fun r => shapeKey r.target

theorem direct_key_hasFrame {P : Shape} (hp : Connected P)
    (h : shapeKey P ∈ directKeys) : HasBoundedFrame P 5621 := by
  obtain ⟨r,hr,he⟩ := List.mem_map.mp h
  have hc := (shapeKey_congruent (connected_nonempty hp)).mpr he.symm
  exact bounded_transport (Bridge.congruent_symmetry hc) (direct_hasFrame hr)

/-- Final structural bridge. The hypotheses are supplied by the independent
certificate catalogue and checked as concrete finite list assertions. -/
theorem all_heptominoes_from_certificates (small seven : List Shape)
    (smallTiles : ∀ P ∈ small, Connected P → Tiles P)
    (sevenTiles : ∀ P ∈ seven, Connected P → Tiles P)
    (smallCover : smallCatalog.all (fun P => (small.map shapeKey).contains (shapeKey P)) = true)
    (sevenCover : catalog.all (fun P => (directKeys ++ seven.map shapeKey).contains (shapeKey P)) = true)
    {P : Shape} (hP : Connected P) (h7 : P.card = 7) : HasBoundedFrame P 5621 := by
  have everySmaller : ∀ S : Shape, Connected S → S.card < 7 → Tiles S := by
    intro S hS hlt
    obtain ⟨T,hT,hST⟩ := all_smaller_in_smallCatalog hS (by omega)
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp smallCover T hT)
    obtain ⟨V,hV,he⟩ := List.mem_map.mp hm
    have hv : Congruent T V :=
      (shapeKey_congruent (connected_nonempty (congruent_connected hS hST))).mpr he.symm
    exact tiles_transport (Bridge.congruent_symmetry (Bridge.congruent_transitive hST hv))
      (smallTiles V hV (congruent_connected hS (Bridge.congruent_transitive hST hv)))
  obtain ⟨Q,hQ,hPQ⟩ := all_heptominoes_in_catalog hP h7
  have hQc := congruent_connected hP hPQ
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp sevenCover Q hQ)
  rcases List.mem_append.mp hm with h | h
  · exact bounded_transport (Bridge.congruent_symmetry hPQ) (direct_key_hasFrame hQc h)
  · obtain ⟨V,hV,he⟩ := List.mem_map.mp h
    have hQV := (shapeKey_congruent (connected_nonempty hQc)).mpr he.symm
    have hPV := Bridge.congruent_transitive hPQ hQV
    have hVc := congruent_connected hP hPV
    exact hasFrame_of_plane_tiling_seven hP h7
      (tiles_transport (Bridge.congruent_symmetry hPV) (sevenTiles V hV hVc)) everySmaller

#print axioms all_heptominoes_from_certificates

end F17.HepCombine
