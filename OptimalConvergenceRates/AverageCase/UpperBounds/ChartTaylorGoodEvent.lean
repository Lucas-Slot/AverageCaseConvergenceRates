import OptimalConvergenceRates.AverageCase.UpperBounds.ChartTaylorOperator
import OptimalConvergenceRates.AverageCase.UpperBounds.ChartLocalMinimaSeparation

/-!
# Coercive Taylor matrices on the good event

The quantitative Hessian stability estimate is integrated along each short Taylor segment. This
gives a positive-definite Taylor matrix uniformly at every spherical local minimum.
-/

open Finset Matrix Set
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

open Kostlan

theorem GoodAtScale.chartTaylorMatrix_posDef_of_close {d D : ℕ}
    (hd : 0 < d) {sign : ℝ} (hsign : sign ^ 2 = 1)
    {G : Form (d + 1) D} {t L : ℝ}
    (hgood : GoodAtScale G t) (ht : 0 < t) (hL : 0 ≤ L)
    (u : Fin d → ℝ) (hu : euclideanNorm u ≤ 1)
    (hxu : stereographic sign u ∈ sphereLocalMinimizerSet G.toMvPolynomial)
    (z : Fin d → ℝ)
    (hvariation : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖chartHessian sign G (u + s • z) - chartHessian sign G u‖ ≤
        L * ‖(u + s • z) - u‖)
    (hclose : 2 * (d : ℝ) * L * ‖z‖ ≤ t) :
    (chartTaylorMatrix sign G u z).PosDef := by
  apply chartTaylorMatrix_posDef_of_hessian_lower
    sign G u z (t / 2) (div_pos ht (by norm_num))
  intro s hs w
  apply hgood.chartHessian_quadratic_lower_near_localMinimizer
    hd hsign ht hL hu hxu (u + s • z)
  · exact hvariation s hs
  · have hsabs : |s| ≤ 1 := by
      rw [abs_of_nonneg hs.1]
      exact hs.2
    have hsegmentNorm : ‖(u + s • z) - u‖ ≤ ‖z‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg z) hsabs
    calc
      2 * (d : ℝ) * L * ‖(u + s • z) - u‖
          ≤ 2 * (d : ℝ) * L * ‖z‖ := by
        gcongr
      _ ≤ t := hclose

/-- One chart-jet Lipschitz constant works for every normalized form and every short segment that
stays in the fixed outer chart ball. -/
theorem exists_uniform_chartTaylorMatrix_posDef
    (sign : ℝ) {d D : ℕ} (hd : 0 < d) (hsign : sign ^ 2 = 1) :
    ∃ L : ℝ, 0 < L ∧
      ∀ (G : Form (d + 1) D) (t : ℝ),
        G.bwNorm = 1 → GoodAtScale G t → 0 < t →
        ∀ (u z : Fin d → ℝ),
          euclideanNorm u ≤ 1 →
          stereographic sign u ∈ sphereLocalMinimizerSet G.toMvPolynomial →
          (∀ s ∈ Icc (0 : ℝ) 1, u + s • z ∈ innerChartOuterBall d) →
          2 * (d : ℝ) * L * ‖z‖ ≤ t →
          (chartTaylorMatrix sign G u z).PosDef := by
  obtain ⟨L, hL, hLip⟩ := exists_uniform_chartJet_lipschitz sign d D 1
  refine ⟨L, hL, ?_⟩
  intro G t hunit hgood ht u z hu hxu hsegment hclose
  apply hgood.chartTaylorMatrix_posDef_of_close hd hsign ht hL.le u hu hxu z
  · intro s hs
    have huOuter : u ∈ innerChartOuterBall d := by
      rw [innerChartOuterBall, Metric.mem_closedBall, dist_zero_right]
      exact (norm_le_one_of_euclideanNorm_le_one hu).trans (by norm_num)
    exact (hLip G hunit.le u huOuter (u + s • z) (hsegment s hs)).2
  · exact hclose

end OptimalConvergenceRates.AverageCase.UpperBounds
