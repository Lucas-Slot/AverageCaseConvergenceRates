import OptimalConvergenceRates.AverageCase.UpperBounds.RationalCharts

/-!
# Uniform bounds for the rational sphere charts

The regular-zero argument only integrates over the Euclidean ball of radius two.  On this
ball the stereographic denominator and conformal scale are bounded by absolute constants.
These elementary estimates isolate the chart-geometry constants from the probabilistic
small-Hessian calculation.
-/

open Finset
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

theorem sum_sq_lt_four_of_euclideanNorm_lt_two {d : ℕ} {u : Fin d → ℝ}
    (hu : Kostlan.euclideanNorm u < 2) : ∑ i, u i ^ 2 < 4 := by
  have hsum_nonneg : 0 ≤ ∑ i, u i ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsqrt_nonneg : 0 ≤ Real.sqrt (∑ i, u i ^ 2) := Real.sqrt_nonneg _
  have hsqrt_sq : (Real.sqrt (∑ i, u i ^ 2)) ^ 2 = ∑ i, u i ^ 2 :=
    Real.sq_sqrt hsum_nonneg
  unfold Kostlan.euclideanNorm at hu
  nlinarith

theorem chartDenominator_lt_five_of_euclideanNorm_lt_two {d : ℕ} {u : Fin d → ℝ}
    (hu : Kostlan.euclideanNorm u < 2) : chartDenominator u < 5 := by
  unfold chartDenominator
  linarith [sum_sq_lt_four_of_euclideanNorm_lt_two hu]

theorem chartDenominator_one_le {d : ℕ} (u : Fin d → ℝ) :
    1 ≤ chartDenominator u := by
  unfold chartDenominator
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The conformal scale is uniformly bounded above on every stereographic chart. -/
theorem chartScale_le_two {d : ℕ} (u : Fin d → ℝ) : chartScale u ≤ 2 := by
  rw [chartScale, div_le_iff₀ (chartDenominator_pos u)]
  nlinarith [chartDenominator_one_le u]

/-- On the radius-two coordinate ball, the conformal scale stays uniformly away from zero. -/
theorem two_fifths_lt_chartScale_of_euclideanNorm_lt_two {d : ℕ} {u : Fin d → ℝ}
    (hu : Kostlan.euclideanNorm u < 2) : 2 / 5 < chartScale u := by
  rw [chartScale, div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 5) (chartDenominator_pos u)]
  nlinarith [chartDenominator_lt_five_of_euclideanNorm_lt_two hu]

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
