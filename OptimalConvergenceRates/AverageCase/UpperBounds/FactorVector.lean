/-
  Dimension-free scalarization for finite vectors of local factors.
-/
import OptimalConvergenceRates.AverageCase.UpperBounds.QuadraticPatches

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

/-- Replacing a vector of factors changes its squared norm by at most the vector error times
the sum of the two norms. The constant is independent of the number of factors. -/
theorem abs_sq_norm_sub_sq_norm_le {J : Type} [Fintype J]
    (g q : EuclideanSpace ℝ J) :
    |‖g‖ ^ 2 - ‖q‖ ^ 2| ≤ ‖g - q‖ * (‖g‖ + ‖q‖) := by
  have hsum : 0 ≤ ‖g‖ + ‖q‖ := by positivity
  calc
    |‖g‖ ^ 2 - ‖q‖ ^ 2| = |‖g‖ - ‖q‖| * (‖g‖ + ‖q‖) := by
      rw [← abs_of_nonneg hsum, ← abs_mul]
      congr 1
      ring
    _ ≤ ‖g - q‖ * (‖g‖ + ‖q‖) :=
      mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le g q) hsum

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
