import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.BinaryQuarticModels
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.MovingRealWindow
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellSampleCenter
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedRegularQuartic

/-! Transfer from the five measured quartic coefficients to the Wiener polynomial
and its directional bounds on actual sampled profiles. -/

noncomputable section

open Set Metric Complex Polynomial Matrix
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem binaryQuarticPolynomial_coeff (q : Fin 5 → ℝ) (i : Fin 5) :
    (binaryQuarticPolynomial q).coeff i = q i.rev := by
  fin_cases i <;> norm_num [binaryQuarticPolynomial,coeff_monomial,coeff_C,Fin.rev]

theorem TaylorParent.measured_quartic_coeff (P : TaylorParent 2) {x : Fin 2 → ℝ}
    (hx : ‖x‖ < (P.L : ℝ)) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hp : HasFPowerSeriesAt P.f p (realSlice x)) (i : Fin 5) :
    (realBinaryRow p 4).coeff i = (movingRealRows (realChartValue P.f) x).2.2 i.rev := by
  have hf := analytic_realChartValue hp.analyticAt
  have h₀ : Pi.single (0 : Fin 2) (1 : ℝ) = ![1,0] := by ext j; fin_cases j <;> simp [Pi.single_apply]
  have h₁ : Pi.single (1 : Fin 2) (1 : ℝ) = ![0,1] := by ext j; fin_cases j <;> simp [Pi.single_apply]
  rw [elliptic_standard_coeff P hx hp, movingRealRows,vertex_output_rows,h₀,h₁]
  exact vertexJets_reverse hf _ _ _ i

theorem TaylorParent.measured_quartic_near (P : TaylorParent 2) {x : Fin 2 → ℝ}
    (hx : ‖x‖ < (P.L : ℝ)) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hp : HasFPowerSeriesAt P.f p (realSlice x)) {q : Fin 5 → ℝ} (hq : q 0 ≠ 0)
    {η : ℝ} (hη : 0 ≤ η) (hnear : ‖(movingRealRows (realChartValue P.f) x).2.2-q‖ ≤ η) (i : ℕ) :
    ‖(realBinaryRow p 4-binaryQuarticPolynomial q).coeff i‖ ≤ η := by
  rw [coeff_sub]
  by_cases hi : i < 5
  · let k : Fin 5 := ⟨i,hi⟩
    change ‖(realBinaryRow p 4).coeff k-(binaryQuarticPolynomial q).coeff k‖ ≤ η
    rw [P.measured_quartic_coeff hx hp,binaryQuarticPolynomial_coeff]
    exact (norm_le_pi_norm ((movingRealRows (realChartValue P.f) x).2.2-q) k.rev).trans hnear
  · have hd : (realBinaryRow p 4).natDegree ≤ 4 := binaryRow_degree _
    rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega : 4 < i)),
        coeff_eq_zero_of_natDegree_lt ((binaryQuarticPolynomial_degree hq).trans_lt (by omega)),
        sub_zero,norm_zero]
    exact hη

private theorem quartic_model_interval {a b h W ε n : ℝ} (hn : 0 ≤ n)
    (hε : 5*ε ≤ min h 1) (hlo : 2*h*n ≤ b) (hhi : b ≤ W*n)
    (herr : |a-b| ≤ 5*ε*n) : h*n ≤ a ∧ a ≤ (W+1)*n := by
  obtain ⟨hl,hu⟩ := abs_le.mp herr
  have he₁ := mul_le_mul_of_nonneg_right (hε.trans (min_le_left h 1)) hn
  have he₂ := mul_le_mul_of_nonneg_right (hε.trans (min_le_right h 1)) hn
  constructor <;> linarith only [hl,hu,he₁,he₂,hlo,hhi]

set_option maxHeartbeats 850000 in
/-- Coefficient neighborhoods of an elliptic limit give a single lower and upper
quartic bound in every real direction. -/
theorem quartic_bounds_near_model {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    {q₀ : ℝ[X]} (hd : q₀.natDegree ≤ 4) {h W ε : ℝ} (hε : 0 ≤ ε)
    (hε' : 5*ε ≤ min h 1) (hc : ∀ i, ‖(realBinaryRow p 4 - q₀).coeff i‖ ≤ ε)
    (hmodel : ∀ y : Fin 2 → ℝ, 2*h*‖y‖^4 ≤ quarticAtPoint y (homogeneousWiener 4 q₀) ∧
      quarticAtPoint y (homogeneousWiener 4 q₀) ≤ W*‖y‖^4) (y : Fin 2 → ℝ) :
    h*‖y‖^4 ≤ directionalCoeff p (realSlice y) 4 ∧
      directionalCoeff p (realSlice y) 4 ≤ (W+1)*‖y‖^4 := by
  have hdq : (realBinaryRow p 4).natDegree ≤ 4 := binaryRow_degree _
  have hdiff : (realBinaryRow p 4-q₀).natDegree ≤ 4 :=
    (natDegree_sub_le (realBinaryRow p 4) q₀).trans (max_le hdq hd)
  have he := eval_quartic_error (realBinaryRow p 4 - q₀) hdiff hε hc y
  have hy : quarticAtPoint y (homogeneousWiener 4 (realBinaryRow p 4)) =
      directionalCoeff p (realSlice y) 4 :=
    (quarticAtPoint_eval y _).trans (fourthTaylorRow_eval p y)
  simp only [map_sub,hy] at he
  exact quartic_model_interval (pow_nonneg (norm_nonneg y) 4) hε' (hmodel y).1 (hmodel y).2 he

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
