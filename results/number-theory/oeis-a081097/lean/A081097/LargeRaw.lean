import A081097.Bounds
import A081097.OrbitBoundBridge

namespace A081097

/-- The finite orbit-signature sum is the CRT-multiplicative divisor convolution. -/
theorem norm_root_bound_eq_convolution (m D : ℕ) :
    OrbitBoundBridge.normRootBound m D = squareDivisorConvolution m D := by
  rw [OrbitBoundBridge.normRootBound_eq_antidiagonal, squareDivisorConvolution,
    ArithmeticFunction.mul_apply]
  rfl

/-- Beyond the analytic cutoff the actual raw orbit-signature count fits
within the homogeneous recurrence-order budget. -/
theorem large_raw_bound (m : ℕ) (hm : 54 ≤ m) :
    2*OrbitBoundBridge.rawOrbitBound m + 1 ≤ m := by
  apply large_squareDivisorConvolutions_bound hm
  rw [OrbitBoundBridge.rawOrbitBound, norm_root_bound_eq_convolution,
    norm_root_bound_eq_convolution]

end A081097
