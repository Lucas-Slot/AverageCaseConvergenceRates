import OptimalConvergenceRates.AverageCase.UpperBounds.ChartLocalMinimaFiniteness
import OptimalConvergenceRates.QuarticConvergence.Sphere.Analysis.UniformSplit

/-!
# Integral Taylor quadratic in a rational sphere chart

The second-order integral remainder gives an exact local quadratic expression around every
stationary chart point. Keeping this scalar identity separate from the later matrix factorization
avoids introducing a matrix square-root assumption.
-/

open Finset Set MeasureTheory
open scoped BigOperators Interval

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

open Kostlan QuarticConvergence

/-- The exact second-order integral remainder of chart evaluation along the segment from `u`
to `u + z`. -/
def chartTaylorQuadratic {d D : ℕ} (sign : ℝ) (G : Form (d + 1) D)
    (u z : Fin d → ℝ) : ℝ :=
  ∫ s in Icc (0 : ℝ) 1,
    (1 - s) * dot (chartHessian sign G (u + s • z) z) z

/-- Taylor integration at a stationary chart point expresses the value increment exactly as the
integrated Hessian quadratic form. -/
theorem chartEvaluation_sub_eq_chartTaylorQuadratic_of_gradient_eq_zero {d D : ℕ}
    (sign : ℝ) (G : Form (d + 1) D) (u z : Fin d → ℝ)
    (hgradient : chartGradient sign G u = 0) :
    chartEvaluation sign G (u + z) - chartEvaluation sign G u =
      chartTaylorQuadratic sign G u z := by
  let line : ℝ → (Fin d → ℝ) := fun s ↦ u + s • z
  let φ : ℝ → ℝ := fun s ↦ chartEvaluation sign G (line s)
  let φ₁ : ℝ → ℝ := fun s ↦ dot (chartGradient sign G (line s)) z
  let φ₂ : ℝ → ℝ := fun s ↦ dot (chartHessian sign G (line s) z) z
  have hline (s : ℝ) : HasDerivAt line z s := by
    convert (hasDerivAt_const (x := s) u).add
      ((hasDerivAt_id' s).smul_const z) using 1
    all_goals simp [line]
  have hφ₁ (s : ℝ) : HasDerivAt φ (φ₁ s) s := by
    have hcomp := (hasFDerivAt_chartEvaluation sign G (line s)).comp_hasDerivAt s (hline s)
    rw [chartEvaluationDifferential_apply_eq_dot] at hcomp
    simpa [φ, φ₁, Function.comp_def] using hcomp
  have hφ₂ (s : ℝ) : HasDerivAt φ₁ (φ₂ s) s := by
    simpa [φ₁, φ₂, line] using hasDerivAt_dot_chartGradient_line sign G u z s
  have hlineCont : Continuous line := by fun_prop
  have hHessianCont : Continuous (fun s ↦ chartHessian sign G (line s)) := by
    exact (continuous_chartHessian sign).comp (continuous_const.prodMk hlineCont)
  have hφ₂cont : Continuous φ₂ := by
    dsimp [φ₂]
    have happ : Continuous (fun s ↦ chartHessian sign G (line s) z) :=
      hHessianCont.clm_apply continuous_const
    unfold dot
    exact continuous_finsetSum Finset.univ fun i _hi ↦
      ((continuous_apply i).comp happ).mul continuous_const
  have hzero : φ₁ 0 = 0 := by
    simp [φ₁, line, hgradient, dot]
  have htaylor := integralTaylor_two hφ₁ hφ₂ hφ₂cont hzero
  simpa [φ, φ₂, line, chartTaylorQuadratic] using htaylor

/-- The exact Taylor identity specialized to a spherical local minimum represented in a chart. -/
theorem chartEvaluation_sub_eq_chartTaylorQuadratic_of_localMinimizer {d D : ℕ}
    {sign : ℝ} (hsign : sign ^ 2 = 1) (G : Form (d + 1) D)
    (u z : Fin d → ℝ)
    (hu : stereographic sign u ∈ sphereLocalMinimizerSet G.toMvPolynomial) :
    chartEvaluation sign G (u + z) - chartEvaluation sign G u =
      chartTaylorQuadratic sign G u z := by
  apply chartEvaluation_sub_eq_chartTaylorQuadratic_of_gradient_eq_zero
  exact chartGradient_eq_zero_of_sphereGradient_eq_zero hsign G u
    (sphereGradient_eq_zero_of_mem_sphereLocalMinimizerSet G hu)

end OptimalConvergenceRates.AverageCase.UpperBounds
