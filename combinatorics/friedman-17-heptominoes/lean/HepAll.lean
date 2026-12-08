import HepCombine
import HepTiles

namespace F17.HepAll

open Friedman17.Witness
open HepCombine HepTiles HepReservoir HepCatalog

def smallerShapes : List Shape := smallCertificates.map fun c => c.shape.toFinset
def tilingHeptominoes : List Shape := hepCertificates.map fun c => c.shape.toFinset

set_option maxRecDepth 10000 in
theorem smaller_coverage :
    smallCatalog.all (fun P => (smallerShapes.map shapeKey).contains (shapeKey P)) = true := by
  native_decide

set_option maxRecDepth 10000 in
theorem seven_coverage :
    catalog.all (fun P => (directKeys ++ tilingHeptominoes.map shapeKey).contains (shapeKey P)) =
      true := by
  native_decide

set_option maxRecDepth 10000 in
theorem classifications_pairwise_distinct :
    (directKeys ++ tilingHeptominoes.map shapeKey).Nodup := by native_decide

theorem tiling_count : tilingHeptominoes.length = 104 := by simp [tilingHeptominoes,hep_length]

theorem tiled_smaller {P : Shape} (hp : P ∈ smallerShapes) (hc : Connected P) : Tiles P := by
  obtain ⟨C,hC,rfl⟩ := List.mem_map.mp hp
  exact certificate_tiles (small_good hC) hc

theorem tiled_seven {P : Shape} (hp : P ∈ tilingHeptominoes) (hc : Connected P) : Tiles P := by
  obtain ⟨C,hC,rfl⟩ := List.mem_map.mp hp
  exact certificate_tiles (hep_good hC) hc

/-- All free seven-cell polyominoes have a distinguishing frame of area at
most 5621. The frame is edge-connected and may have holes. The distinguishing
maximum is positive and is compared with every connected shape of any area. -/
theorem all_heptominoes {P : Shape} (hP : Connected P) (h7 : P.card = 7) :
    HasBoundedFrame P 5621 :=
  all_heptominoes_from_certificates smallerShapes tilingHeptominoes
    (fun _ => tiled_smaller) (fun _ => tiled_seven) smaller_coverage seven_coverage hP h7

#print axioms all_heptominoes

end F17.HepAll
