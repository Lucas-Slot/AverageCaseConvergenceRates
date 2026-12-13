import OptimalConvergenceRates.AverageCase.UpperBounds.ChartMinimizerSeparation
import OptimalConvergenceRates.AverageCase.UpperBounds.ChartLocalMinimaCoercivity
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Quantitative separation of spherical local minima in rational charts

Coercivity of the chart Hessian along a short segment makes the chart gradient strongly
monotone. Since both endpoints representing sphere local minima have zero chart gradient,
distinct minimizers must be quantitatively separated.
-/

open Finset Matrix Set
open scoped BigOperators InnerProductSpace

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

open Kostlan

theorem GoodAtScale.eq_of_chart_localMinimizers_close {d D : ℕ}
    (hd : 0 < d) {sign : ℝ} (hsign : sign ^ 2 = 1)
    {G : Form (d + 1) D} {t L : ℝ}
    (hgood : GoodAtScale G t) (ht : 0 < t) (hL : 0 ≤ L)
    (u : Fin d → ℝ) (hu : euclideanNorm u ≤ 1)
    (hxu : stereographic sign u ∈ sphereLocalMinimizerSet G.toMvPolynomial)
    (v : Fin d → ℝ) (hv : euclideanNorm v ≤ 1)
    (hxv : stereographic sign v ∈ sphereLocalMinimizerSet G.toMvPolynomial)
    (hvariation : ∀ z ∈ innerChartOuterBall d,
      ‖chartHessian sign G z - chartHessian sign G u‖ ≤ L * ‖z - u‖)
    (hclose : 2 * (d : ℝ) * L * ‖v - u‖ ≤ t) :
    u = v := by
  let w : Fin d → ℝ := v - u
  let φ : ℝ → ℝ := fun s ↦ dot (chartGradient sign G (u + s • w)) w
  have huOuter : u ∈ innerChartOuterBall d := by
    rw [innerChartOuterBall, Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_one_of_euclideanNorm_le_one hu).trans (by norm_num)
  have hvOuter : v ∈ innerChartOuterBall d := by
    rw [innerChartOuterBall, Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_one_of_euclideanNorm_le_one hv).trans (by norm_num)
  have hsegment (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      u + s • w ∈ innerChartOuterBall d := by
    simpa [w] using
      (innerChartOuterBall_isConvex d).add_smul_sub_mem huOuter hvOuter hs
  have hsegmentNorm (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖(u + s • w) - u‖ ≤ ‖v - u‖ := by
    have hsabs : |s| ≤ 1 := by
      rw [abs_of_nonneg hs.1]
      exact hs.2
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    simpa [w] using
      mul_le_mul_of_nonneg_right hsabs (norm_nonneg (v - u))
  have hcoercive (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      (t / 2) * euclideanNorm w ^ 2 ≤
        dot (chartHessian sign G (u + s • w) w) w := by
    apply hgood.chartHessian_quadratic_lower_near_localMinimizer
      hd hsign ht hL hu hxu (u + s • w)
    · exact hvariation _ (hsegment s hs)
    · calc
        2 * (d : ℝ) * L * ‖(u + s • w) - u‖
            ≤ 2 * (d : ℝ) * L * ‖v - u‖ := by
          gcongr
          exact hsegmentNorm s hs
        _ ≤ t := hclose
  have hderiv (s : ℝ) : HasDerivAt φ
      (dot (chartHessian sign G (u + s • w) w) w) s := by
    exact hasDerivAt_dot_chartGradient_line sign G u w s
  have hlower : ∀ s ∈ interior (Icc (0 : ℝ) 1),
      (t / 2) * euclideanNorm w ^ 2 ≤ deriv φ s := by
    intro s hs
    rw [(hderiv s).deriv]
    exact hcoercive s (interior_subset hs)
  have hgrowth := (convex_Icc (0 : ℝ) 1).mul_sub_le_image_sub_of_le_deriv
    (fun s _ ↦ (hderiv s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hderiv s).differentiableAt.differentiableWithinAt)
    hlower 0 (by simp) 1 (by simp) (by norm_num)
  have hgradu : chartGradient sign G u = 0 :=
    chartGradient_eq_zero_of_sphereGradient_eq_zero hsign G u
      (sphereGradient_eq_zero_of_mem_sphereLocalMinimizerSet G hxu)
  have hgradv : chartGradient sign G v = 0 :=
    chartGradient_eq_zero_of_sphereGradient_eq_zero hsign G v
      (sphereGradient_eq_zero_of_mem_sphereLocalMinimizerSet G hxv)
  have hφzero : φ 0 = 0 := by simp [φ, hgradu, dot]
  have hφone : φ 1 = 0 := by simp [φ, w, hgradv, dot]
  rw [hφzero, hφone] at hgrowth
  norm_num at hgrowth
  have hwSq : euclideanNorm w ^ 2 = 0 := by
    nlinarith [sq_nonneg (euclideanNorm w)]
  have hwNorm : euclideanNorm w = 0 := (sq_eq_zero_iff).mp hwSq
  have hw : w = 0 := (euclideanNorm_eq_zero_iff w).mp hwNorm
  exact (sub_eq_zero.mp (by simpa [w] using hw)).symm

/-- Uniform quantitative uniqueness in either rational sphere chart. -/
theorem exists_uniform_eq_of_chart_localMinimizers_close
    (sign : ℝ) {d D : ℕ} (hd : 0 < d) (hsign : sign ^ 2 = 1) :
    ∃ L : ℝ, 0 < L ∧
      ∀ (G : Form (d + 1) D) (t : ℝ),
        G.bwNorm = 1 → GoodAtScale G t → 0 < t →
        ∀ (u v : Fin d → ℝ),
          euclideanNorm u ≤ 1 →
          stereographic sign u ∈ sphereLocalMinimizerSet G.toMvPolynomial →
          euclideanNorm v ≤ 1 →
          stereographic sign v ∈ sphereLocalMinimizerSet G.toMvPolynomial →
          2 * (d : ℝ) * L * ‖v - u‖ ≤ t → u = v := by
  obtain ⟨L, hL, hLip⟩ := exists_uniform_chartJet_lipschitz sign d D 1
  refine ⟨L, hL, ?_⟩
  intro G t hunit hgood ht u v hu hxu hv hxv hclose
  apply hgood.eq_of_chart_localMinimizers_close hd hsign ht hL.le u hu hxu v hv hxv
  · intro z hz
    have huOuter : u ∈ innerChartOuterBall d := by
      rw [innerChartOuterBall, Metric.mem_closedBall, dist_zero_right]
      exact (norm_le_one_of_euclideanNorm_le_one hu).trans (by norm_num)
    exact (hLip G hunit.le u huOuter z hz).2
  · exact hclose

/-- Distinct good local minima in one inner chart cannot be closer than the coercivity scale. -/
theorem exists_uniform_chart_localMinimizer_separation
    (sign : ℝ) {d D : ℕ} (hd : 0 < d) (hsign : sign ^ 2 = 1) :
    ∃ L : ℝ, 0 < L ∧
      ∀ (G : Form (d + 1) D) (t : ℝ),
        G.bwNorm = 1 → GoodAtScale G t → 0 < t →
        ∀ (u v : Fin d → ℝ),
          euclideanNorm u ≤ 1 →
          stereographic sign u ∈ sphereLocalMinimizerSet G.toMvPolynomial →
          euclideanNorm v ≤ 1 →
          stereographic sign v ∈ sphereLocalMinimizerSet G.toMvPolynomial →
          u ≠ v → t < 2 * (d : ℝ) * L * ‖v - u‖ := by
  obtain ⟨L, hL, hclose⟩ :=
    exists_uniform_eq_of_chart_localMinimizers_close sign hd hsign
  refine ⟨L, hL, ?_⟩
  intro G t hunit hgood ht u v hu hxu hv hxv huv
  exact lt_of_not_ge fun hle ↦
    huv (hclose G t hunit hgood ht u v hu hxu hv hxv hle)

end OptimalConvergenceRates.AverageCase.UpperBounds
