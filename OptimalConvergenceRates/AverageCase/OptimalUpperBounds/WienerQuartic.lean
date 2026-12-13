import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerEvaluation
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.GrowthQuartics

/-! Identification of the low Wiener projection with a polynomial, with the
quartic growth bound needed outside the image of the analytic deformation. -/

noncomputable section

open Finset MvPolynomial Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def lowPowers : Finset (ℕ × ℕ) :=
  ((range 5) ×ˢ (range 5)).filter (fun i ↦ i.1+i.2 ≤ 4)

@[simp] theorem mem_lowPowers (i : ℕ × ℕ) : i ∈ lowPowers ↔ i.1+i.2 ≤ 4 := by
  simp only [lowPowers,mem_filter,mem_product,mem_range]; omega

def wienerQuartic (F : BidiskWiener) : MvPolynomial (Fin 2) ℝ :=
  ∑ i ∈ lowPowers, C (F i) * (X 0)^i.1 * (X 1)^i.2

theorem wienerQuartic_degree (F : BidiskWiener) : (wienerQuartic F).totalDegree ≤ 4 := by
  apply totalDegree_finsetSum_le
  intro i hi
  have h := (mem_lowPowers i).mp hi
  apply (totalDegree_mul ..).trans
  have h0 : ((C (F i) : MvPolynomial (Fin 2) ℝ) * (X 0)^i.1).totalDegree ≤ i.1 :=
    (totalDegree_mul ..).trans (by simp only [totalDegree_C,zero_add,totalDegree_X_pow]; exact le_rfl)
  simpa only [totalDegree_X_pow] using (show _ ≤ 4 from by omega : ((C (F i) : MvPolynomial (Fin 2) ℝ)*(X 0)^i.1).totalDegree + i.2 ≤ 4)

theorem wienerLow_finite (F : BidiskWiener) :
    wienerLow F = ∑ i ∈ lowPowers, F i • seriesMonomial i := by
  let c (i : ℕ × ℕ) := lp.evalCLM ℝ (fun _ : ℕ × ℕ ↦ ℝ) 1 i
  have H : wienerLow = ∑ i ∈ lowPowers, (c i).smulRight (seriesMonomial i) := by
    apply coefficientSeries_ext
    intro j
    rw [wienerLow,coefficientSeriesLift_monomial]
    simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply]
    have he (i) : c i (seriesMonomial j) = if j=i then 1 else 0 := by
      change lp.single (E := fun _ : ℕ × ℕ ↦ ℝ) 1 j (1:ℝ) i=_
      by_cases h : j=i <;> simp [h,lp.coeFn_single,Pi.single_apply,eq_comm]
    simp only [he,ite_smul,one_smul,zero_smul]
    simp [wienerLowColumn,eq_comm]
  have hc (i) : c i F=F i := rfl
  simpa only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,hc] using
    congrArg (fun L : BidiskWiener →L[ℝ] BidiskWiener ↦ L F) H

theorem wienerLow_eval (F : BidiskWiener) {z : ℂ × ℂ} (hz : ‖z‖ ≤ 1) :
    wienerEval (wienerLow F) z = complexPolynomialValue (wienerQuartic F) ![z.1,z.2] := by
  rw [← wienerCharacter_eval _ hz,wienerLow_finite,map_sum]
  simp [wienerCharacter,complexPolynomialValue,wienerQuartic,bidiskMonomial,Complex.real_smul,mul_assoc]

theorem wienerQuartic_growth (F : BidiskWiener) (x : Fin 2 → ℝ) :
    |eval x (wienerQuartic F)| ≤ ‖F‖*(max 1 ‖x‖)^4 := by
  let R := max 1 ‖x‖
  have hR : 1 ≤ R := le_max_left ..
  have hR' : 0 ≤ R := zero_le_one.trans hR
  simp only [wienerQuartic,map_sum,map_mul,map_pow,eval_C,eval_X]
  apply (abs_sum_le_sum_abs ..).trans
  calc _ ≤ ∑ i ∈ lowPowers, ‖F i‖*R^4 := by
        apply sum_le_sum
        intro i hi
        have hwise (j : Fin 2) : |x j| ≤ R := (norm_le_pi_norm x j).trans (le_max_right ..)
        rw [abs_mul,abs_mul,abs_pow,abs_pow,mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        calc _ ≤ R^i.1*R^i.2 := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hwise 0) _)
                (pow_le_pow_left₀ (abs_nonneg _) (hwise 1) _) (by positivity) (pow_nonneg hR' _)
             _ ≤ R^4 := by rw [← pow_add]; exact pow_le_pow_right₀ hR ((mem_lowPowers _).mp hi)
       _ ≤ ‖F‖*R^4 := by
        rw [← sum_mul,← (coefficient_norm_sum F).tsum_eq]
        exact mul_le_mul_of_nonneg_right ((coefficient_norm_sum F).summable.sum_le_tsum _ (fun _ _ ↦ norm_nonneg _)) (pow_nonneg hR' _)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
