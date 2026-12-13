import OptimalConvergenceRates.AverageCase.UpperBounds.ExteriorGapCompactness

/-!
# Quantitative exterior gap on the good event

Strong chart convexity gives an order-`t^3` lower bound on every inner patch boundary.
Compactness then propagates that same bound to the entire complement of the inner patches.
-/

open Finset Set Metric MvPolynomial
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

open Kostlan QuarticConvergence SphereBallTransfers

theorem centered_eval_lower_on_localMinimizerCoreBoundary
    {d D : ℕ} (hd : 0 < d) {a t L : ℝ}
    (ha : 0 < a) (ha16 : a ≤ 1 / 16) (hL : 0 < L)
    (hcloseRadius : 4 * (d : ℝ) * L * a ≤ 1)
    {G : Form (d + 1) D} (hunit : G.bwNorm = 1)
    (hgood : GoodAtScale G t) (ht : 0 < t) (ht1 : t ≤ 1)
    (hHessianPlus : ∀ u ∈ innerChartOuterBall d, ∀ v ∈ innerChartOuterBall d,
      ‖chartHessian 1 G v - chartHessian 1 G u‖ ≤ L * ‖v - u‖)
    (hHessianMinus : ∀ u ∈ innerChartOuterBall d, ∀ v ∈ innerChartOuterBall d,
      ‖chartHessian (-1) G v - chartHessian (-1) G u‖ ≤ L * ‖v - u‖)
    (p : SphereLocalMinimum G) (x : Fin (d + 1) → ℝ)
    (hx : x ∈ sphereSet (d + 1))
    (hdist : dist x p.1 = (a * t) / 2) :
    (a / (8 * (d : ℝ))) ^ 2 * t ^ 3 ≤
      MvPolynomial.eval x
        (G.toMvPolynomial - MvPolynomial.C (spherePolyMin G.toMvPolynomial)) := by
  have hpNorm : euclideanNorm p.1 = 1 := euclideanNorm_eq_one_of_mem_sphereSet p.2.1
  have hxNorm : euclideanNorm x = 1 := euclideanNorm_eq_one_of_mem_sphereSet hx
  have hambient : ‖x - p.1‖ ≤ 1 / 4 := by
    calc
      ‖x - p.1‖ = dist x p.1 := by simp [dist_eq_norm]
      _ = (a * t) / 2 := hdist
      _ ≤ ((1 / 16) * 1) / 2 := by gcongr
      _ ≤ 1 / 4 := by norm_num
  let sign : ℝ := preferredChartSign p.1
  let u : Fin d → ℝ := preferredChartCoordinate p.1
  let v : Fin d → ℝ := stereographicInverse sign x
  let z : Fin d → ℝ := v - u
  have hsign : sign ^ 2 = 1 := by simp [sign, preferredChartSign_sq]
  have hphemi : 0 ≤ sign * p.1 (Fin.last d) := by
    simpa [sign] using preferredChartSign_mul_last_nonneg p.1
  have hu : euclideanNorm u ≤ 1 := by
    simpa [u] using preferredChartCoordinate_le_one p.2.1
  have hpReconstruct : stereographic sign u = p.1 := by
    simpa [sign, u] using stereographic_preferredChartCoordinate p.2.1
  obtain ⟨_hpden, _hpdenUpper, hxden⟩ :=
    inverseDenominator_bounds_near_hemisphere hsign hpNorm hxNorm hphemi hambient
  have hxdenpos : 0 < 1 + sign * x (Fin.last d) := by linarith
  have hxReconstruct : stereographic sign v = x :=
    stereographic_stereographicInverse_of_ne hsign hxNorm (ne_of_gt hxdenpos)
  have hv : v ∈ innerChartOuterBall d :=
    stereographicInverse_mem_outerBall_near_hemisphere
      hsign hpNorm hxNorm hphemi hambient
  have huOuter : u ∈ innerChartOuterBall d := by
    rw [innerChartOuterBall, mem_closedBall, dist_zero_right]
    exact (norm_le_one_of_euclideanNorm_le_one hu).trans (by norm_num)
  have hsegment : ∀ s ∈ Icc (0 : ℝ) 1, u + s • z ∈ innerChartOuterBall d := by
    intro s hs
    simpa [z] using (innerChartOuterBall_isConvex d).add_smul_sub_mem huOuter hv hs
  have hzUpper : ‖z‖ ≤ 4 * ‖x - p.1‖ := by
    simpa [z, v, u, preferredChartCoordinate] using
      norm_stereographicInverse_sub_le_near_hemisphere
        hsign hpNorm hxNorm hphemi hambient
  have hzClose : 2 * (d : ℝ) * L * ‖z‖ ≤ t := by
    have hdreal : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
    have hzPatch : ‖z‖ ≤ 2 * a * t := by
      calc
        ‖z‖ ≤ 4 * ‖x - p.1‖ := hzUpper
        _ = 4 * dist x p.1 := by simp [dist_eq_norm]
        _ = 2 * a * t := by rw [hdist]; ring
    calc
      2 * (d : ℝ) * L * ‖z‖ ≤ 2 * (d : ℝ) * L * (2 * a * t) :=
        mul_le_mul_of_nonneg_left hzPatch
          (mul_nonneg (mul_nonneg (by norm_num) hdreal.le) hL.le)
      _ = (4 * (d : ℝ) * L * a) * t := by ring
      _ ≤ 1 * t := mul_le_mul_of_nonneg_right hcloseRadius ht.le
      _ = t := one_mul t
  have hpMem : stereographic sign u ∈ sphereLocalMinimizerSet G.toMvPolynomial := by
    rw [hpReconstruct]
    exact p.2
  have hvariation : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖chartHessian sign G (u + s • z) - chartHessian sign G u‖ ≤
        L * ‖(u + s • z) - u‖ := by
    intro s hs
    by_cases hpLast : 0 ≤ p.1 (Fin.last d)
    · have hsignOne : sign = 1 := by simp [sign, preferredChartSign, hpLast]
      simpa [hsignOne] using hHessianPlus u huOuter (u + s • z) (hsegment s hs)
    · have hsignMinus : sign = -1 := by simp [sign, preferredChartSign, hpLast]
      simpa [hsignMinus] using hHessianMinus u huOuter (u + s • z) (hsegment s hs)
  have hHessianLower : ∀ s ∈ Icc (0 : ℝ) 1,
      (t / 2) * euclideanNorm z ^ 2 ≤
        dot (chartHessian sign G (u + s • z) z) z := by
    intro s hs
    apply hgood.chartHessian_quadratic_lower_near_localMinimizer
      hd hsign ht hL.le hu hpMem (u + s • z)
    · exact hvariation s hs
    · have hsabs : |s| ≤ 1 := by rw [abs_of_nonneg hs.1]; exact hs.2
      have hsegmentNorm : ‖(u + s • z) - u‖ ≤ ‖z‖ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg z) hsabs
      exact (mul_le_mul_of_nonneg_left hsegmentNorm
        (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg d)) hL.le)).trans hzClose
  have hTaylorLower : (t / 4) * euclideanNorm z ^ 2 ≤
      chartTaylorQuadratic sign G u z := by
    have h := chartTaylorQuadratic_lower_of_hessian_lower
      sign G u z (t / 2) hHessianLower
    convert h using 1 <;> ring
  have hzLowerNorm : (a * t) / (4 * (d : ℝ)) ≤ ‖z‖ := by
    have h := norm_chartCoordinate_sub_lower_of_stereographic_eq
      hd hsign hxReconstruct hpReconstruct
    rw [show ‖x - p.1‖ = dist x p.1 by simp [dist_eq_norm], hdist] at h
    convert h using 1 <;> ring
  have hzLowerEuclidean : (a * t) / (4 * (d : ℝ)) ≤ euclideanNorm z :=
    hzLowerNorm.trans (norm_le_euclideanNorm z)
  have hscaledTaylor : (a / (8 * (d : ℝ))) ^ 2 * t ^ 3 ≤
      (t / 4) * euclideanNorm z ^ 2 := by
    have hlowNonneg : 0 ≤ (a * t) / (4 * (d : ℝ)) := by positivity
    have hsq : ((a * t) / (4 * (d : ℝ))) ^ 2 ≤ euclideanNorm z ^ 2 :=
      (sq_le_sq₀ hlowNonneg (Real.sqrt_nonneg _)).2 hzLowerEuclidean
    calc
      (a / (8 * (d : ℝ))) ^ 2 * t ^ 3 =
          (t / 4) * ((a * t) / (4 * (d : ℝ))) ^ 2 := by
        field_simp [ne_of_gt (Nat.cast_pos.mpr hd : (0 : ℝ) < d)]
        <;> ring
      _ ≤ (t / 4) * euclideanNorm z ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
  have hinc : chartEvaluation sign G (u + z) - chartEvaluation sign G u =
      chartTaylorQuadratic sign G u z :=
    chartEvaluation_sub_eq_chartTaylorQuadratic_of_localMinimizer
      hsign G u z hpMem
  have hcentered : chartTaylorQuadratic sign G u z ≤
      MvPolynomial.eval x
        (G.toMvPolynomial - MvPolynomial.C (spherePolyMin G.toMvPolynomial)) := by
    rw [← hinc]
    have huz : u + z = v := by simp [z]
    simp only [chartEvaluation, Form.eval, huz, hxReconstruct, hpReconstruct,
      MvPolynomial.eval_sub, MvPolynomial.eval_C]
    exact sub_le_sub_left
      (spherePolyMin_le_eval G.toMvPolynomial p.1 p.2.1) _
  exact hscaledTaylor.trans (hTaylorLower.trans hcentered)

/-- The quantitative boundary estimate propagates to the entire exterior of the open core
balls around all spherical local minima. -/
theorem centered_eval_lower_outside_goodEvent_localMinimizerCores
    {d D : ℕ} (hd : 0 < d) {a t L : ℝ}
    (ha : 0 < a) (ha16 : a ≤ 1 / 16) (hL : 0 < L)
    (hcloseRadius : 4 * (d : ℝ) * L * a ≤ 1)
    {G : Form (d + 1) D} (hunit : G.bwNorm = 1)
    (hgood : GoodAtScale G t) (ht : 0 < t) (ht1 : t ≤ 1)
    (hHessianPlus : ∀ u ∈ innerChartOuterBall d, ∀ v ∈ innerChartOuterBall d,
      ‖chartHessian 1 G v - chartHessian 1 G u‖ ≤ L * ‖v - u‖)
    (hHessianMinus : ∀ u ∈ innerChartOuterBall d, ∀ v ∈ innerChartOuterBall d,
      ‖chartHessian (-1) G v - chartHessian (-1) G u‖ ≤ L * ‖v - u‖) :
    ∀ x ∈ sphereSet (d + 1),
      (∀ p : SphereLocalMinimum G, (a * t) / 2 ≤ dist x p.1) →
      (a / (8 * (d : ℝ))) ^ 2 * t ^ 3 ≤
        MvPolynomial.eval x
          (G.toMvPolynomial - MvPolynomial.C (spherePolyMin G.toMvPolynomial)) := by
  have hfinite := hgood.sphereLocalMinimizerSet_finite hd hunit ht
  have hgeneral := centered_eval_lower_outside_localMinimizerBalls G.toMvPolynomial hfinite
    (r := (a * t) / 2) (beta := (a / (8 * (d : ℝ))) ^ 2 * t ^ 3)
    (by positivity) (by
      intro c hc x hx hdist
      exact centered_eval_lower_on_localMinimizerCoreBoundary hd ha ha16 hL hcloseRadius
        hunit hgood ht ht1 hHessianPlus hHessianMinus ⟨c, hc⟩ x hx hdist)
  intro x hx hout
  exact hgeneral x hx (fun c hc ↦ hout ⟨c, hc⟩)

end OptimalConvergenceRates.AverageCase.UpperBounds
