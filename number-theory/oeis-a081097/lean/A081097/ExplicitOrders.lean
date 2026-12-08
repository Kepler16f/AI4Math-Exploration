import A081097.Orders
import A081097.Certificates

namespace A081097
namespace Cert

local instance : Fact (1 < (101 : ℕ)) := ⟨by decide⟩

/-! Concrete minimum-order theorems for the three evaluated interleaved Pell
sequences. Identification with the floor-defined sequence is a separate step. -/

/-- Upper and lower bounds for the constant-coefficient orders. Lower bounds
apply to any starting index of the proposed relation. -/
def ExactOrders (a : ℕ → ℤ) (affine homogeneous : ℕ) : Prop :=
  let A : ℕ → ℚ := fun n => (a n : ℚ)
  HasAffineRecurrence A affine ∧ HasHomogeneousRecurrence A homogeneous ∧
    (∀ d < affine, ¬ HasEventuallyAffineRecurrence A d) ∧
    (∀ d < homogeneous, ¬ HasEventuallyHomogeneousRecurrence A d)

theorem seq2_min_orders : ExactOrders seq2 2 3 := by
  refine orders_of_mod_leftInverse_and_stride (a := seq2) (r := 1) (p := 101)
    (by decide) 6 (-2) ?_
    (modMatrix 2 invDiff2) (modMatrix 3 invSeq2) invDiff2_matrix invSeq2_matrix
  intro n
  simpa [sub_eq_add_neg] using seq2_shift n

theorem seq5_min_orders : ExactOrders seq5 8 9 := by
  refine orders_of_mod_leftInverse_and_stride (a := seq5) (r := 4) (p := 101)
    (by decide) 322 (-64) ?_
    (modMatrix 8 invDiff5) (modMatrix 9 invSeq5) invDiff5_matrix invSeq5_matrix
  intro n
  simpa [sub_eq_add_neg] using seq5_shift n

theorem seq13_min_orders : ExactOrders seq13 14 15 := by
  refine orders_of_mod_leftInverse_and_stride (a := seq13) (r := 7) (p := 101)
    (by decide) 1684802 (-129600) ?_
    (modMatrix 14 invDiff13) (modMatrix 15 invSeq13) invDiff13_matrix invSeq13_matrix
  intro n
  simpa [sub_eq_add_neg] using seq13_shift n

-- Deliberately keep the scopes explicit; these are constant-coefficient results.
theorem seq5_no_eventual_affine_lag5 :
    ¬ HasEventuallyAffineRecurrence (fun n => (seq5 n : ℚ)) 5 :=
  seq5_min_orders.2.2.1 5 (by decide)

theorem seq5_no_eventual_homogeneous_lag5 :
    ¬ HasEventuallyHomogeneousRecurrence (fun n => (seq5 n : ℚ)) 5 :=
  seq5_min_orders.2.2.2 5 (by decide)

end Cert
end A081097
