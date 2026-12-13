import OptimalConvergenceRates.AverageCase.UpperBounds.SphereLocalMinima
import OptimalConvergenceRates.AverageCase.UpperBounds.ChartMinimizerSeparation

/-!
# Local minima in rational sphere charts

Constrained spherical local minima pull back to ordinary chart local minima. Second-order
Fermat then makes their chart Hessians nonnegative, without a manifold Hessian API.
-/

open MvPolynomial Set Finset Filter
open scoped BigOperators Topology

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

open Kostlan QuarticConvergence SphereBallTransfers

theorem chartEvaluationDifferential_apply_eq_dot {d D : ℕ}
    (sign : ℝ) (G : Form (d + 1) D) (u w : Fin d → ℝ) :
    chartEvaluationDifferential sign G u w = dot (chartGradient sign G u) w := by
  calc
    chartEvaluationDifferential sign G u w =
        chartEvaluationDifferential sign G u (∑ b, w b • Pi.single b 1) :=
      congrArg (chartEvaluationDifferential sign G u) (pi_eq_sum_univ' w)
    _ = ∑ b, w b * chartGradient sign G u b := by
      rw [map_sum]
      simp only [map_smul, chartEvaluationDifferential_single, smul_eq_mul]
    _ = dot (chartGradient sign G u) w := by
      unfold dot
      apply Finset.sum_congr rfl
      intro b _hb
      ring

theorem isLocalMin_chartEvaluation_of_mem_sphereLocalMinimizerSet {d D : ℕ}
    {sign : ℝ} (hsign : sign ^ 2 = 1) (G : Form (d + 1) D)
    {u : Fin d → ℝ}
    (hu : stereographic sign u ∈ sphereLocalMinimizerSet G.toMvPolynomial) :
    IsLocalMin (chartEvaluation sign G) u := by
  have hstereoWithin : Tendsto (stereographic sign) (𝓝 u)
      (𝓝[sphereSet (d + 1)] (stereographic sign u)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(continuous_stereographic sign).continuousAt,
      Filter.Eventually.of_forall ?_⟩
    intro v
    simpa only [sphereSet, sphereQuadratic, map_sum, map_pow, eval_X,
      Set.mem_ofPred_eq] using sum_sq_stereographic hsign v
  have hcomp := hu.2.comp_of_tendsto hstereoWithin
  change IsLocalMin
    (fun v ↦ MvPolynomial.eval (stereographic sign v) G.toMvPolynomial) u
  exact hcomp

/-- The chart Hessian has nonnegative quadratic form at every constrained local minimum. -/
theorem chartHessian_quadratic_nonneg_of_localMinimizer {d D : ℕ}
    {sign : ℝ} (hsign : sign ^ 2 = 1) (G : Form (d + 1) D)
    (u w : Fin d → ℝ)
    (hu : stereographic sign u ∈ sphereLocalMinimizerSet G.toMvPolynomial) :
    0 ≤ dot (chartHessian sign G u w) w := by
  let line : ℝ → (Fin d → ℝ) := fun s ↦ u + s • w
  let H : ℝ → ℝ := fun s ↦ chartEvaluation sign G (line s)
  let H₁ : ℝ → ℝ := fun s ↦ dot (chartGradient sign G (line s)) w
  have hline (s : ℝ) : HasDerivAt line w s := by
    convert (hasDerivAt_const (x := s) u).add
      ((hasDerivAt_id' s).smul_const w) using 1
    all_goals simp [line]
  have hH (s : ℝ) : HasDerivAt H (H₁ s) s := by
    have hcomp := (hasFDerivAt_chartEvaluation sign G (line s)).comp_hasDerivAt s (hline s)
    rw [chartEvaluationDifferential_apply_eq_dot] at hcomp
    simpa [H, H₁, Function.comp_def] using hcomp
  have hH₁ (s : ℝ) : HasDerivAt H₁
      (dot (chartHessian sign G (line s) w) w) s := by
    simpa [H₁, line] using hasDerivAt_dot_chartGradient_line sign G u w s
  have hHcont : ContDiff ℝ 2 H := by
    exact (contDiff_chartEvaluation sign G).comp
      (by simpa [line] using
        (contDiff_const.add (contDiff_id.smul contDiff_const) :
          ContDiff ℝ 2 (fun s : ℝ ↦ u + s • w)))
  have hchartMin := isLocalMin_chartEvaluation_of_mem_sphereLocalMinimizerSet
    hsign G hu
  have hmin : IsLocalMin H 0 := by
    have hchartMin0 : IsLocalMin (chartEvaluation sign G) (line 0) := by
      simpa [line] using hchartMin
    have hcomp := hchartMin0.comp_continuous (hline 0).continuousAt
    simpa [H, Function.comp_def] using hcomp
  have hsecondNonneg := iteratedDeriv_two_nonneg_of_isLocalMin hHcont hmin
  have hderivH : deriv H = H₁ := by
    funext s
    exact (hH s).deriv
  have hsecond : iteratedDeriv 2 H 0 = dot (chartHessian sign G u w) w := by
    calc
      iteratedDeriv 2 H 0 = deriv (iteratedDeriv 1 H) 0 := by
        rw [show 2 = 1 + 1 by omega, iteratedDeriv_succ]
      _ = deriv H₁ 0 := by rw [iteratedDeriv_one, hderivH]
      _ = dot (chartHessian sign G (line 0) w) w := (hH₁ 0).deriv
      _ = dot (chartHessian sign G u w) w := by simp [line]
  rwa [hsecond] at hsecondNonneg

end OptimalConvergenceRates.AverageCase.UpperBounds
