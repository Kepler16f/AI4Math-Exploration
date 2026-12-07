import Witness
import Bridge

namespace F17.Minima

open Friedman17.Witness

/-- The minimum is an attained area, with no smaller area distinguishing at a
positive packing multiplicity. -/
def IsMinimumArea (P : Shape) (a : ℕ) : Prop :=
  (∃ F k, F.card = a ∧ 0 < k ∧ Distinguishing F P k) ∧
    ∀ F k, 0 < k → Distinguishing F P k → a ≤ F.card

/-- At area 15, any distinguishing witness for a hexomino is already a
certificate of the exact minimum: it needs no large external negative run. -/
theorem minimum_of_fifteen_witness {F P : Shape} {k : ℕ} (hq : P.card = 6)
    (harea : F.card = 15) (hk : 0 < k) (h : Distinguishing F P k) :
    IsMinimumArea P 15 := by
  refine ⟨⟨F,k,harea,hk,h⟩, ?_⟩
  intro G j hj hG
  exact Bridge.positive_witness_lower_bound hG hj hq

theorem record_metadata :
    records.all (fun r => decide (r.target.card = 6 ∧ 0 < r.count)) = true := by native_decide

theorem atlas_matches_records :
    records.map (fun r => r.target) = ShapeCoverage.atlasTargets.map List.toFinset := by native_decide

theorem distinct_d4_record_keys : (records.map fun r => shapeKey r.target).Nodup := by native_decide

theorem five_fifteen : (records.filter fun r => r.area == 15).length = 5 := by native_decide

theorem all_fifteen_records_minimal (r : Record) (hr : r ∈ records) (ha : r.area = 15) :
    IsMinimumArea r.target 15 := by
  have hm := of_decide_eq_true (List.all_eq_true.mp record_metadata r hr)
  have hv := all_records_verified r hr
  exact minimum_of_fifteen_witness hm.1 (hv.1.trans ha) hm.2 hv.2

#print axioms minimum_of_fifteen_witness
#print axioms distinct_d4_record_keys
#print axioms all_fifteen_records_minimal

end F17.Minima
