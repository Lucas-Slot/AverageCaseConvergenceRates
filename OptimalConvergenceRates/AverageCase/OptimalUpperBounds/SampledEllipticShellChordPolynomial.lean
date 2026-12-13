import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellChordExterior
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! # The angular model is a quartic in the projective chord chart -/

noncomputable section
open Complex Polynomial Set
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def ellipticChartModelPolynomial (a : ℝ) (c k u : ℂ) : ℝ[X] :=
  let v := c*u^2
  let w := k*u^4
  monomial 4 (ellipticChordModel a c k u)+monomial 3 (-2*v.im-4*w.im)+
    monomial 2 (2*a-6*w.re)+monomial 1 (-2*v.im+4*w.im)+monomial 0 (a-v.re+w.re)

theorem elliptic_chart_model_eval (a : ℝ) (c k u : ℂ) (hu : ‖u‖=1) (x : ℝ) :
    (ellipticChartModelPolynomial a c k u).eval x = ellipticHomogeneousChordModel a c k (u*((x:ℂ)+I)) := by
  let z : ℂ := (x:ℂ)+I
  have he : ‖z‖^2 = x^2+1 := by rw [←Complex.normSq_eq_norm_sq]; simp [z,Complex.normSq_apply]; ring
  have he₄ : ‖z‖^4=(x^2+1)^2 := by rw [show ‖z‖^4=(‖z‖^2)^2 by ring,he]
  change _ = ellipticHomogeneousChordModel a c k (u*z)
  simp only [ellipticChartModelPolynomial,ellipticChordModel,ellipticHomogeneousChordModel,
    eval_add,eval_monomial,norm_mul,hu,one_mul,he,he₄,mul_pow,←mul_assoc]
  simp [z,pow_succ,Complex.mul_re,Complex.mul_im]
  <;> ring

theorem elliptic_chart_model_fourth (a : ℝ) (c k u : ℂ) :
    (derivative^[4] (ellipticChartModelPolynomial a c k u)) = C (24*ellipticChordModel a c k u) := by
  simp [Function.iterate_succ_apply',ellipticChartModelPolynomial,derivative_monomial,
    ←C_mul_X_pow_eq_monomial]
  apply Polynomial.funext
  intro x
  simp
  <;> ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
