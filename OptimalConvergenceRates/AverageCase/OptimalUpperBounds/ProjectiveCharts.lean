import OptimalConvergenceRates.AverageCase.Kostlan.FormGeometry
import OptimalConvergenceRates.AverageCase.Kostlan.BombieriWeyl
import OptimalConvergenceRates.AverageCase.Kostlan.Evaluation
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Basic

/-! The complex rational projective chart and its real restriction to the sphere. -/

noncomputable section

open Finset MvPolynomial
open OptimalConvergenceRates.SphereBallTransfers OptimalConvergenceRates.QuarticConvergence
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def chartNumerator {n D : ℕ} (G : Form (n+1) D) (z : Fin n → ℂ) : ℂ :=
  ∑ a, (G a : ℂ) * ∏ i : Fin n, z i ^ (a.val i.castSucc).val

def chartDenominator {n : ℕ} (z : Fin n → ℂ) : ℂ := 1 + ∑ i, z i ^ 2

def projectiveValue {n d : ℕ} (G : Form (n+1) (2*d)) (z : Fin n → ℂ) : ℂ :=
  chartNumerator G z / (chartDenominator z)^d

def centeredChart {n d : ℕ} (G : Form (n+1) (2*d)) (z : Fin n → ℂ) : ℂ :=
  projectiveValue G z - (spherePolyMin G.toMvPolynomial : ℝ)

/-- The chart denominator stays in the right half-plane throughout a uniform tube. -/
theorem chartDenominator_re {n : ℕ} (z : Fin n → ℂ) :
    (chartDenominator z).re = 1 + ∑ i, (z i).re^2 - ∑ i, (z i).im^2 := by
  simp [chartDenominator, sq, Complex.mul_re, sum_add_distrib, sum_neg_distrib, sub_eq_add_neg, add_assoc]

theorem chartDenominator_norm_lower {n : ℕ} {z : Fin n → ℂ} (hz : ∑ i, (z i).im^2 ≤ 1/2) :
    1/2 ≤ ‖chartDenominator z‖ := by
  apply le_trans _ (Complex.re_le_norm _)
  rw [chartDenominator_re]
  linarith [sum_nonneg (s := univ) (fun (i : Fin n) _ ↦ sq_nonneg (z i).re)]

theorem analyticAt_centeredChart {n d : ℕ} (G : Form (n+1) (2*d)) {z : Fin n → ℂ}
    (hz : chartDenominator z ≠ 0) : AnalyticAt ℂ (centeredChart G) z := by
  have hx (i : Fin n) : AnalyticAt ℂ (fun w : Fin n → ℂ ↦ w i) z :=
    (ContinuousLinearMap.proj i : (Fin n → ℂ) →L[ℂ] ℂ).analyticAt z
  have hN : AnalyticAt ℂ (chartNumerator G) z := by
    apply Finset.analyticAt_fun_sum
    intro a _
    exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ ↦ (hx i).pow _)
  have hD : AnalyticAt ℂ (fun w : Fin n → ℂ ↦ (chartDenominator w)^d) z := by
    exact (analyticAt_const.add (Finset.analyticAt_fun_sum _ fun i _ ↦ (hx i).pow 2)).pow d
  exact (hN.div hD (pow_ne_zero d hz)).sub analyticAt_const

theorem chartNumerator_bound {n D : ℕ} (G : Form (n+1) D) {R : ℝ} (hR : 1 ≤ R)
    {z : Fin n → ℂ} (hz : ∀ i, ‖z i‖ ≤ R) : ‖chartNumerator G z‖ ≤ G.coeffL1*R^D := by
  rw [chartNumerator, Form.coeffL1, sum_mul]
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro a _
  rw [norm_mul, norm_prod, Complex.norm_real, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have he := a.property
  rw [Fin.sum_univ_castSucc] at he
  calc _ ≤ ∏ i : Fin n, R^(a.val i.castSucc).val := by
         apply prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
         intro i _
         rw [norm_pow]
         exact pow_le_pow_left₀ (norm_nonneg _) (hz i) _
       _ ≤ R^D := by rw [prod_pow_eq_pow_sum]; apply pow_le_pow_right₀ hR; omega

/-- Uniform amplitude on the coefficient annulus and a fixed complex chart neighborhood. -/
theorem centeredChart_bound {n d : ℕ} (G : Form (n+1) (2*d)) {R : ℝ} (hR : 1 ≤ R)
    {z : Fin n → ℂ} (hz : ∀ i, ‖z i‖ ≤ R) (hi : ∑ i, (z i).im^2 ≤ 1/2) :
    ‖centeredChart G z‖ ≤ G.bwNorm * Form.coefficientRadiusBound (n+1) (2*d) * (R^(2*d)*2^d+1) := by
  obtain ⟨x,hx,hmin⟩ := spherePolyMin_mem (Nat.zero_lt_succ n) G.toMvPolynomial
  have hm := G.abs_eval_toMvPolynomial_le_coeffL1 x hx
  rw [hmin] at hm
  have hD := chartDenominator_norm_lower hi
  have hD' : (1/2:ℝ)^d ≤ ‖chartDenominator z‖^d := pow_le_pow_left₀ (by norm_num) hD d
  have H := norm_sub_le (projectiveValue G z) (spherePolyMin G.toMvPolynomial : ℂ)
  change ‖centeredChart G z‖ ≤ _ at H
  apply H.trans
  rw [projectiveValue, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have hfrac : ‖chartNumerator G z‖ / ‖chartDenominator z‖^d ≤ (G.coeffL1*R^(2*d))*2^d := by
    have hnon := G.coeffL1_nonneg
    have hRp : 0 ≤ R := zero_le_one.trans hR
    calc _ ≤ (G.coeffL1*R^(2*d))/(1/2:ℝ)^d := by
           exact div_le_div₀ (by positivity) (chartNumerator_bound G hR hz) (by positivity) hD'
         _ = _ := by simp [div_eq_mul_inv]
  calc _ ≤ G.coeffL1*(R^(2*d)*2^d+1) := by linarith [hfrac,hm]
       _ ≤ _ := mul_le_mul_of_nonneg_right (Form.coeffL1_le_bwNorm_mul_coefficientRadiusBound G) (by positivity)

def chartLift {n : ℕ} (x : Fin n → ℝ) : Fin (n+1) → ℝ := Fin.lastCases 1 x

def chartPoint {n : ℕ} (x : Fin n → ℝ) (i : Fin (n+1)) :=
  (Real.sqrt (1 + ∑ j, x j ^ 2))⁻¹ * chartLift x i

theorem chartPoint_mem {n : ℕ} (x : Fin n → ℝ) : chartPoint x ∈ sphereSet (n+1) := by
  have h : 0 < 1 + ∑ i, x i ^ 2 := by positivity
  change eval (chartPoint x) (∑ i, X i ^ 2 : MvPolynomial (Fin (n+1)) ℝ) = 1
  simp only [map_sum,map_pow,eval_X,chartPoint,mul_pow,← mul_sum,inv_pow,Real.sq_sqrt h.le]
  rw [Fin.sum_univ_castSucc]
  simp [chartLift, add_comm, h.ne']

theorem projectiveValue_real {n d : ℕ} (G : Form (n+1) (2*d)) (x : Fin n → ℝ) :
    projectiveValue G (fun i ↦ (x i:ℂ)) = (G.eval (chartPoint x):ℂ) := by
  have hn : chartNumerator G (fun i ↦ (x i:ℂ)) = (G.eval (chartLift x):ℂ) := by
    rw [Form.eval_eq_sum, chartNumerator]
    push_cast
    apply sum_congr rfl
    intro a _
    rw [Fin.prod_univ_castSucc]
    simp [chartLift]
  have hd : chartDenominator (fun i ↦ (x i:ℂ)) = ((1+∑ i, x i^2:ℝ):ℂ) := by simp [chartDenominator]
  have h : 0 < 1 + ∑ i, x i ^ 2 := by positivity
  rw [projectiveValue, hn, hd]
  change _ = (eval (fun i ↦ _ * chartLift x i) G.toMvPolynomial : ℂ)
  rw [Kostlan.eval_scaled_argument G.toMvPolynomial_isHomogeneous, pow_mul, inv_pow, Real.sq_sqrt h.le]
  push_cast
  unfold Form.eval
  ring

theorem centeredChart_real_nonnegative {n d : ℕ} (G : Form (n+1) (2*d)) (x : Fin n → ℝ) :
    0 ≤ (centeredChart G (fun i ↦ (x i:ℂ))).re := by
  rw [centeredChart, projectiveValue_real]
  simpa [Form.eval] using sub_nonneg.mpr (spherePolyMin_le_eval G.toMvPolynomial _ (chartPoint_mem x))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
