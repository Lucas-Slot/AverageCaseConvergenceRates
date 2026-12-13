import OptimalConvergenceRates.AverageCase.UpperBounds.RationalChartHessian

/-!
# Linearity of chart jets in the polynomial
-/

open Finset

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan


theorem chartGradient_add {d D : ℕ} (sign : ℝ)
    (G H : Form (d + 1) D) (u : Fin d → ℝ) :
    chartGradient sign (G + H) u = chartGradient sign G u + chartGradient sign H u := by
  ext a
  simp [chartGradient, dot, Form.ambientGradient, Form.toMvPolynomial,
    Finset.sum_add_distrib, add_mul]

theorem chartGradient_smul {d D : ℕ} (sign c : ℝ)
    (G : Form (d + 1) D) (u : Fin d → ℝ) :
    chartGradient sign (c • G) u = c • chartGradient sign G u := by
  ext a
  simp [chartGradient, dot, Form.ambientGradient, Form.toMvPolynomial_smul,
    Finset.mul_sum, mul_assoc]

theorem chartHessian_add {d D : ℕ} (sign : ℝ)
    (G H : Form (d + 1) D) (u : Fin d → ℝ) :
    chartHessian sign (G + H) u = chartHessian sign G u + chartHessian sign H u := by
  have hactual := hasFDerivAt_chartGradient sign (G + H) u
  have hsum := (hasFDerivAt_chartGradient sign G u).add
    (hasFDerivAt_chartGradient sign H u)
  have hfun : chartGradient sign (G + H) =
      fun v ↦ chartGradient sign G v + chartGradient sign H v := by
    funext v
    exact chartGradient_add sign G H v
  rw [hfun] at hactual
  exact hactual.unique hsum

theorem chartHessian_smul {d D : ℕ} (sign c : ℝ)
    (G : Form (d + 1) D) (u : Fin d → ℝ) :
    chartHessian sign (c • G) u = c • chartHessian sign G u := by
  have hactual := hasFDerivAt_chartGradient sign (c • G) u
  have hsmul := (hasFDerivAt_chartGradient sign G u).const_smul c
  have hfun : chartGradient sign (c • G) = fun v ↦ c • chartGradient sign G v := by
    funext v
    exact chartGradient_smul sign c G v
  rw [hfun] at hactual
  exact hactual.unique hsmul

@[simp]
theorem chartGradient_zero_form {d D : ℕ} (sign : ℝ) (u : Fin d → ℝ) :
    chartGradient sign (0 : Form (d + 1) D) u = 0 := by
  simpa using chartGradient_smul sign 0 (0 : Form (d + 1) D) u

@[simp]
theorem chartHessian_zero_form {d D : ℕ} (sign : ℝ) (u : Fin d → ℝ) :
    chartHessian sign (0 : Form (d + 1) D) u = 0 := by
  simpa using chartHessian_smul sign 0 (0 : Form (d + 1) D) u

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
