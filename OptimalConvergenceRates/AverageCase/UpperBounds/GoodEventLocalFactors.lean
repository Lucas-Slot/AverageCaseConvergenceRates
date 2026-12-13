import OptimalConvergenceRates.AverageCase.UpperBounds.ChartLocalFactors

/-!
# Uniform exact local factors on the good event

For every spherical local minimum, the short chart Taylor increment has an exact finite
sum-of-squares representation whose factors share one deterministic curvature-scale jet
budget.
-/

open Finset Matrix Set
open scoped BigOperators MatrixOrder

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

open Kostlan

theorem exists_uniform_goodEvent_chartLocalQuadraticFactors
    (sign : ℝ) {d D : ℕ} (hd : 0 < d) (hsign : sign ^ 2 = 1) (q : ℕ) :
    ∃ L B : ℝ, 0 < L ∧ 0 < B ∧
      ∀ (G : Form (d + 1) D) (t : ℝ),
        G.bwNorm ≤ 1 → GoodAtScale G t → 0 < t → t ≤ 1 →
        ∀ (u z : Fin d → ℝ),
          euclideanNorm u ≤ 1 →
          stereographic sign u ∈ sphereLocalMinimizerSet G.toMvPolynomial →
          (∀ s ∈ Icc (0 : ℝ) 1, u + s • z ∈ innerChartOuterBall d) →
          z ∈ Metric.closedBall (0 : Fin d → ℝ) 1 →
          8 * (d : ℝ) * L * ‖z‖ ≤ t →
          (chartEvaluation sign G (u + z) - chartEvaluation sign G u =
              ∑ r : Fin d, (chartLocalQuadraticFactor sign G u r z) ^ 2) ∧
            ∀ r : Fin d,
              HasScaledJetBoundAt q t B
                (chartLocalQuadraticFactor sign G u r) z := by
  obtain ⟨L, M, hL, hM, hwhitened⟩ :=
    exists_uniform_chartWhitenedTaylorMatrix_entry_jets sign hd hsign q
  obtain ⟨K, hK, hHessian⟩ :=
    exists_uniform_chartHessian_norm_le_bwNorm sign d D
  let B₀ : ℝ := (d : ℝ) * ((2 : ℝ) ^ q * chartSchurJetBudget d q M *
    ((d : ℝ) * max 1 K))
  let B : ℝ := B₀ + 1
  have hB₀ : 0 ≤ B₀ := by
    dsimp [B₀]
    exact mul_nonneg (Nat.cast_nonneg d)
      (mul_nonneg
        (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) q)
          (chartSchurJetBudget_nonneg d q M))
        (mul_nonneg (Nat.cast_nonneg d)
          (zero_le_one.trans (le_max_left 1 K))))
  have hB : 0 < B := by
    dsimp [B]
    linarith
  refine ⟨L, B, hL, hB, ?_⟩
  intro G t hG hgood ht ht1 u z hu hxu hsegment hz hclose
  obtain ⟨hquad, hentries⟩ :=
    hwhitened G t hG hgood ht ht1 u z hu hxu hsegment hz hclose
  have hH : (chartHessianMatrix sign G u).PosDef :=
    hgood.chartHessianMatrix_posDef_of_localMinimizer hsign ht hu hxu
  have huOuter : u ∈ innerChartOuterBall d := by
    rw [innerChartOuterBall, Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_one_of_euclideanNorm_le_one hu).trans (by norm_num)
  have hdiag (j : Fin d) : chartHessianMatrix sign G u j j ≤ K := by
    calc
      chartHessianMatrix sign G u j j ≤ ‖chartHessian sign G u‖ :=
        chartHessianMatrix_diagonal_le_norm sign G u j
      _ ≤ K * G.bwNorm := hHessian G u huOuter
      _ ≤ K * 1 := mul_le_mul_of_nonneg_left hG hK.le
      _ = K := mul_one K
  have hznorm : ‖z‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hz
  constructor
  · exact chartLocalQuadraticFactor_exact hsign G u z hxu hH hquad
  · intro r
    have hjets := chartLocalQuadraticFactor_hasScaledJetBoundAt
      sign G u z hentries hquad hH hK.le hdiag ht1 hznorm r
    exact hjets.mono_budget (by dsimp [B, B₀]; linarith)

end OptimalConvergenceRates.AverageCase.UpperBounds
