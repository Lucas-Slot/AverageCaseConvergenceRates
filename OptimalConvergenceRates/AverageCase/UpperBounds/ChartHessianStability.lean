import OptimalConvergenceRates.AverageCase.UpperBounds.ChartMinimizerCoercivity
import OptimalConvergenceRates.AverageCase.UpperBounds.ConcreteChartDetector

/-!
# Stability of coercive chart Hessians

A quantitative operator-norm perturbation estimate propagates the minimizer Hessian lower
bound to a whole chart neighborhood.
-/

open Finset Matrix
open scoped BigOperators InnerProductSpace

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

open Kostlan

theorem norm_le_euclideanNorm {d : ℕ} (x : Fin d → ℝ) :
    ‖x‖ ≤ euclideanNorm x := by
  have hsum_nonneg : 0 ≤ ∑ j, x j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
  intro i
  rw [Real.norm_eq_abs]
  have hi : x i ^ 2 ≤ ∑ j, x j ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
  nlinarith [sq_abs (x i), abs_nonneg (x i), Real.sqrt_nonneg (∑ j, x j ^ 2),
    Real.sq_sqrt hsum_nonneg]

theorem abs_dot_le_euclideanNorm_mul {d : ℕ} (x y : Fin d → ℝ) :
    |dot x y| ≤ euclideanNorm x * euclideanNorm y := by
  rw [show dot x y = ⟪WithLp.toLp 2 y, WithLp.toLp 2 x⟫_ℝ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dot, dotProduct]]
  simpa [norm_toLp_eq_euclideanNorm, mul_comm] using
    abs_real_inner_le_norm (WithLp.toLp 2 y) (WithLp.toLp 2 x)

theorem abs_dot_continuousLinearMap_le_card_mul_opNorm {d : ℕ}
    (hd : 0 < d) (A : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (w : Fin d → ℝ) :
    |dot (A w) w| ≤ (d : ℝ) * ‖A‖ * euclideanNorm w ^ 2 := by
  calc
    |dot (A w) w| ≤ euclideanNorm (A w) * euclideanNorm w :=
      abs_dot_le_euclideanNorm_mul (A w) w
    _ ≤ ((d : ℝ) * ‖A w‖) * euclideanNorm w := by
      exact mul_le_mul_of_nonneg_right (euclideanNorm_le_card_mul_norm hd (A w))
        (Real.sqrt_nonneg _)
    _ ≤ ((d : ℝ) * (‖A‖ * ‖w‖)) * euclideanNorm w := by
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      exact mul_le_mul_of_nonneg_left (A.le_opNorm w) (Nat.cast_nonneg d)
    _ ≤ ((d : ℝ) * (‖A‖ * euclideanNorm w)) * euclideanNorm w := by
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
      exact mul_le_mul_of_nonneg_left (norm_le_euclideanNorm w) (norm_nonneg A)
    _ = (d : ℝ) * ‖A‖ * euclideanNorm w ^ 2 := by ring

theorem GoodAtScale.chartHessian_quadratic_lower_near_minimizer {d D : ℕ}
    (hd : 0 < d) {sign : ℝ} (hsign : sign ^ 2 = 1)
    {G : Form (d + 1) D} {t L : ℝ}
    (hgood : GoodAtScale G t) (ht : 0 < t) (_hL : 0 ≤ L)
    {u : Fin d → ℝ} (hu : euclideanNorm u ≤ 1)
    (hx : stereographic sign u ∈ sphereMinimizerSet G.toMvPolynomial)
    (v : Fin d → ℝ)
    (hvariation : ‖chartHessian sign G v - chartHessian sign G u‖ ≤
      L * ‖v - u‖)
    (hclose : 2 * (d : ℝ) * L * ‖v - u‖ ≤ t)
    (w : Fin d → ℝ) :
    (t / 2) * euclideanNorm w ^ 2 ≤ dot (chartHessian sign G v w) w := by
  let A := chartHessian sign G v - chartHessian sign G u
  have hcenter := hgood.chartHessian_quadratic_lower hsign ht hu hx w
  have herror : |dot (A w) w| ≤
      (t / 2) * euclideanNorm w ^ 2 := by
    calc
      |dot (A w) w| ≤ (d : ℝ) * ‖A‖ * euclideanNorm w ^ 2 :=
        abs_dot_continuousLinearMap_le_card_mul_opNorm hd A w
      _ ≤ ((d : ℝ) * (L * ‖v - u‖)) * euclideanNorm w ^ 2 := by
        gcongr
      _ ≤ (t / 2) * euclideanNorm w ^ 2 := by
        gcongr
        nlinarith
  have hdiff : dot (A w) w =
      dot (chartHessian sign G v w) w - dot (chartHessian sign G u w) w := by
    dsimp [A]
    change dot (fun i ↦ chartHessian sign G v w i - chartHessian sign G u w i) w = _
    unfold dot
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib]
  rw [hdiff] at herror
  have hlowerError := (abs_le.mp herror).1
  nlinarith

/-- A single deterministic chart-jet Lipschitz constant controls the coercive
neighborhood of every minimizer of every Bombieri--Weyl unit form. -/
theorem exists_uniform_chartHessian_quadratic_lower_near_minimizers
    (sign : ℝ) {d D : ℕ} (hd : 0 < d) (hsign : sign ^ 2 = 1) :
    ∃ L : ℝ, 0 < L ∧
      ∀ (G : Form (d + 1) D) (t : ℝ),
        G.bwNorm = 1 → GoodAtScale G t → 0 < t →
        ∀ (u : Fin d → ℝ), euclideanNorm u ≤ 1 →
          stereographic sign u ∈ sphereMinimizerSet G.toMvPolynomial →
          ∀ v ∈ innerChartOuterBall d,
            2 * (d : ℝ) * L * ‖v - u‖ ≤ t →
            ∀ w : Fin d → ℝ,
              (t / 2) * euclideanNorm w ^ 2 ≤
                dot (chartHessian sign G v w) w := by
  obtain ⟨L, hL, hLip⟩ := exists_uniform_chartJet_lipschitz sign d D 1
  refine ⟨L, hL, ?_⟩
  intro G t hunit hgood ht u hu hxmin v hv hclose w
  have huOuter : u ∈ innerChartOuterBall d := by
    rw [innerChartOuterBall, Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_one_of_euclideanNorm_le_one hu).trans (by norm_num)
  apply hgood.chartHessian_quadratic_lower_near_minimizer
    hd hsign ht hL.le hu hxmin v
  · exact (hLip G hunit.le u huOuter v hv).2
  · exact hclose

end OptimalConvergenceRates.AverageCase.UpperBounds
