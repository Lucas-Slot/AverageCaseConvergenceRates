import OptimalConvergenceRates.AverageCase.UpperBounds.ChartHessianGrowth
import OptimalConvergenceRates.AverageCase.UpperBounds.ScalarShiftUniform

/-!
# Coordinate-matrix form of the Kostlan chart-jet law

Updating the pole-value Gaussian coordinate leaves the frozen Hessian block unchanged and
subtracts an exact scalar multiple of the identity from its coordinate matrix.
-/

open Matrix

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan

@[simp]
theorem removePoleValue_update_value {d D : ℕ}
    (z : StandardCoeff (d + 1) D) (r : ℝ) :
    removePoleValue (WithLp.toLp 2
      (Function.update z.ofLp (poleValueIndex d D) r)) = removePoleValue z := by
  ext a
  by_cases ha : a = poleValueIndex d D
  · subst a
    simp
  · simp [removePoleValue, poleValueBasis, ha]

@[simp]
theorem update_value_apply {d D : ℕ}
    (z : StandardCoeff (d + 1) D) (r : ℝ) :
    WithLp.toLp 2 (Function.update z.ofLp (poleValueIndex d D) r)
        (poleValueIndex d D) = r := by
  simp

/-- Coordinate-matrix version of the exact frozen scalar-shift decomposition. -/
theorem chartHessianMatrix_chartRotatedForm_decomposition
    {d D : ℕ} {sign : ℝ} (hsign : sign ^ 2 = 1) (hEven : Even D)
    (u : Fin d → ℝ) (z : StandardCoeff (d + 1) D) :
    chartHessianMatrix sign (chartRotatedForm hsign u z) u =
      chartHessianMatrix sign
          (chartRotatedForm hsign u (removePoleValue z)) u -
        ((D : ℝ) * chartScale u ^ 2 * z (poleValueIndex d D)) •
          (1 : Matrix (Fin d) (Fin d) ℝ) := by
  unfold chartHessianMatrix
  rw [chartHessian_chartRotatedForm_decomposition hsign hEven]
  simp

theorem chartHessianMatrix_chartRotatedForm_update_value
    {d D : ℕ} {sign : ℝ} (hsign : sign ^ 2 = 1) (hEven : Even D)
    (u : Fin d → ℝ) (z : StandardCoeff (d + 1) D) (r : ℝ) :
    chartHessianMatrix sign
        (chartRotatedForm hsign u
          (WithLp.toLp 2 (Function.update z.ofLp (poleValueIndex d D) r))) u =
      chartHessianMatrix sign
          (chartRotatedForm hsign u (removePoleValue z)) u -
        (((D : ℝ) * chartScale u ^ 2) * r) •
          (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [chartHessianMatrix_chartRotatedForm_decomposition hsign hEven]
  simp [mul_assoc]

theorem chartJacobian_chartRotatedForm_update_value
    {d D : ℕ} {sign : ℝ} (hsign : sign ^ 2 = 1) (hEven : Even D)
    (u : Fin d → ℝ) (z : StandardCoeff (d + 1) D) (r : ℝ) :
    chartJacobian sign
        (chartRotatedForm hsign u
          (WithLp.toLp 2 (Function.update z.ofLp (poleValueIndex d D) r))) u =
      |(chartHessianMatrix sign
          (chartRotatedForm hsign u (removePoleValue z)) u -
        (((D : ℝ) * chartScale u ^ 2) * r) •
          (1 : Matrix (Fin d) (Fin d) ℝ)).det| := by
  unfold chartJacobian
  rw [← chartHessianMatrix_det]
  rw [chartHessianMatrix_chartRotatedForm_update_value hsign hEven]

theorem chartMinStretch_update_value_lt_implies_matrix
    {d D : ℕ} (hd : 0 < d) {sign : ℝ} (hsign : sign ^ 2 = 1)
    (hEven : Even D) (u : Fin d → ℝ)
    (z : StandardCoeff (d + 1) D) (r ρ : ℝ)
    (hsmall : chartMinStretch sign
      (chartRotatedForm hsign u
        (WithLp.toLp 2 (Function.update z.ofLp (poleValueIndex d D) r))) u < ρ) :
    HasSmallStretch
      (chartHessianMatrix sign
          (chartRotatedForm hsign u (removePoleValue z)) u -
        (((D : ℝ) * chartScale u ^ 2) * r) •
          (1 : Matrix (Fin d) (Fin d) ℝ)) ρ := by
  rw [← chartHessianMatrix_chartRotatedForm_update_value hsign hEven]
  exact chartMinStretch_small_implies_matrix sign hd _ u hsmall

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
