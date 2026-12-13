import OptimalConvergenceRates.AverageCase.UpperBounds.WhitenedTaylorJets

/-!
# Uniform whitened Taylor jets on the good event

The compact chart estimates, good-event Hessian coercivity, and constant-whitening
calculus are combined into one local theorem.  Its constants depend only on the fixed
dimension, degree, chart, and derivative order.
-/

open Finset Matrix Set MeasureTheory
open scoped BigOperators MatrixOrder

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

open Kostlan

theorem exists_uniform_chartWhitenedTaylorMatrix_entry_jets
    (sign : ℝ) {d D : ℕ} (hd : 0 < d) (hsign : sign ^ 2 = 1) (q : ℕ) :
    ∃ L M : ℝ, 0 < L ∧ 0 < M ∧
      ∀ (G : Form (d + 1) D) (t : ℝ),
        G.bwNorm ≤ 1 → GoodAtScale G t → 0 < t → t ≤ 1 →
        ∀ (u z : Fin d → ℝ),
          euclideanNorm u ≤ 1 →
          stereographic sign u ∈ sphereLocalMinimizerSet G.toMvPolynomial →
          (∀ s ∈ Icc (0 : ℝ) 1, u + s • z ∈ innerChartOuterBall d) →
          z ∈ Metric.closedBall (0 : Fin d → ℝ) 1 →
          8 * (d : ℝ) * L * ‖z‖ ≤ t →
          Matrix.HasQuadraticBounds (3 / 4 : ℝ) (5 / 4 : ℝ)
              (chartWhitenedTaylorMatrix sign G u z) ∧
            ∀ i j : Fin d,
              HasScaledJetBoundAt q t M
                (fun w : Fin d → ℝ ↦
                  chartWhitenedTaylorMatrix sign G u w i j) z := by
  obtain ⟨L, hL, hLip⟩ := exists_uniform_chartJet_lipschitz sign d D 1
  obtain ⟨C, hC, hJets⟩ :=
    exists_uniform_chartTaylorMatrix_entry_jets sign d D q
  let M : ℝ := max (5 / 4 : ℝ) (2 * (d : ℝ) ^ 2 * C)
  have hM : 0 < M := by
    exact (by norm_num : (0 : ℝ) < 5 / 4).trans_le (le_max_left _ _)
  refine ⟨L, M, hL, hM, ?_⟩
  intro G t hG hgood ht ht1 u z hu hxu hsegment hz hclose
  have huOuter : u ∈ innerChartOuterBall d := by
    rw [innerChartOuterBall, Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_one_of_euclideanNorm_le_one hu).trans (by norm_num)
  have hvariation : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖chartHessian sign G (u + s • z) - chartHessian sign G u‖ ≤
        L * ‖(u + s • z) - u‖ := by
    intro s hs
    exact (hLip G hG u huOuter (u + s • z) (hsegment s hs)).2
  have hH : (chartHessianMatrix sign G u).PosDef :=
    hgood.chartHessianMatrix_posDef_of_localMinimizer hsign ht hu hxu
  have hlower (v : Fin d → ℝ) :
      t * dotProduct v v ≤
        dotProduct v ((chartHessianMatrix sign G u).mulVec v) := by
    have h := hgood.chartHessian_quadratic_lower_of_localMinimizer
      hsign ht hu hxu v
    rw [← dotProduct_self_eq_euclideanNorm_sq] at h
    simpa [chartHessianMatrix_mulVec, dot, dotProduct, mul_comm] using h
  have hquad : Matrix.HasQuadraticBounds (3 / 4 : ℝ) (5 / 4 : ℝ)
      (chartWhitenedTaylorMatrix sign G u z) :=
    hgood.chartWhitenedTaylorMatrix_hasQuadraticBounds
      hd hsign ht hL.le u hu hxu z hvariation hclose
  have hraw : ∀ (k l : Fin d) (r : ℕ), r ≤ q →
      ‖iteratedFDeriv ℝ r
        (fun w : Fin d → ℝ ↦ chartTaylorMatrix sign G u w k l) z‖ ≤ C := by
    intro k l r hr
    exact hJets k l r hr G hG u huOuter z hz
  refine ⟨hquad, ?_⟩
  intro i j
  simpa [M] using
    chartWhitenedTaylorMatrix_entry_hasScaledJetBoundAt_of_bounds
      sign G u z hH ht ht1 hlower hC.le hraw hquad i j

end OptimalConvergenceRates.AverageCase.UpperBounds
