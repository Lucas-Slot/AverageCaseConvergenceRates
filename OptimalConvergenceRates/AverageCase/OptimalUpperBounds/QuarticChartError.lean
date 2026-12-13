import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealToComplexError
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PolynomialChartGrowth

/-! A fourth-degree real approximation on the inner chart controls the full complex
error, uniformly on the quarter-size complex cap. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem quartic_chart_error {n : ℕ} (f : (Fin n → ℂ) → ℂ) {M η r : ℝ} (hr : 0 < r)
    (hr' : r ≤ 1/2) (hf : AnalyticOnNhd ℂ f (ball 0 1)) (hM : ∀ z ∈ ball 0 1, ‖f z‖ ≤ M)
    (Q : MvPolynomial (Fin n) ℝ) (hQ : Q.totalDegree ≤ 4)
    (he : ∀ x : Fin n → ℝ, ‖x‖ ≤ r →
      ‖f (fun i ↦ (x i:ℂ)) - (MvPolynomial.eval x Q : ℂ)‖ ≤ η) (z : Fin n → ℂ) (hz : ‖z‖ ≤ r/4) :
    ‖f z-MvPolynomial.eval₂Hom ofRealHom z Q‖ ≤ 81*η+164*M*r^5 := by
  let R : NNReal := ⟨r⁻¹, inv_nonneg.mpr hr.le⟩
  let u (i : Fin n) : ℂ := (z i).re
  let v (i : Fin n) : ℂ := (z i).im
  let w (t : ℂ) (i : Fin n) := u i+t*v i
  have hw (t : ℂ) (ht : t ∈ closedBall 0 R) : w t ∈ ball 0 1 := by
    have H (i) := (norm_le_pi_norm z i).trans hz
    have hti : ‖t‖ ≤ r⁻¹ := mem_closedBall_zero_iff.mp ht
    apply mem_ball_zero_iff.mpr
    apply lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ r/4+1/4)).mpr ?_) (by linarith)
    intro i
    apply (norm_add_le ..).trans
    rw [norm_mul]
    have hu : ‖u i‖ ≤ r/4 := by simpa [u,Real.norm_eq_abs] using (abs_re_le_norm _).trans (H i)
    have hv : ‖v i‖ ≤ r/4 := by simpa [v,Real.norm_eq_abs] using (abs_im_le_norm _).trans (H i)
    apply add_le_add hu
    exact (mul_le_mul hti hv (norm_nonneg _) (inv_nonneg.mpr hr.le)).trans_eq (by field_simp)
  have hwa (t : ℂ) : AnalyticAt ℂ w t := by
    apply Differentiable.analyticAt
    apply differentiable_pi.mpr
    intro i
    change Differentiable ℂ (fun t : ℂ ↦ u i+t*v i)
    fun_prop
  let P := polynomialLine Q ofRealHom u v
  have hP (t : ℂ) : P.eval t = MvPolynomial.eval₂Hom ofRealHom (w t) Q := polynomialLine_eval .. 
  have h := quartic_complex_line_error (f := f ∘ w) (R := R) (η := η)
    (by change 2 ≤ r⁻¹; rw [inv_eq_one_div]; exact (le_div_iff₀ hr).mpr (by linarith))
    (fun t ht ↦ (hf _ (hw t ht)).comp (hwa t)) (fun t ht ↦ hM _ (hw t ht))
    P ((polynomialLine_degree Q _ u v).trans hQ)
  have herr (t : ℝ) (ht : |t| ≤ 1) : ‖(f ∘ w) t-P.eval (t:ℂ)‖ ≤ η := by
    let x (i : Fin n) := (z i).re+t*(z i).im
    have heq : w (t:ℂ) = fun i ↦ (x i:ℂ) := by funext i; simp [w,u,v,x]
    have hx : ‖x‖ ≤ r := by
      apply (pi_norm_le_iff_of_nonneg hr.le).mpr
      intro i
      have hh := (norm_le_pi_norm z i).trans hz
      change |(z i).re+t*(z i).im| ≤ _
      apply (abs_add_le ..).trans
      rw [abs_mul]
      linarith [(abs_re_le_norm _).trans hh,(mul_le_of_le_one_left (abs_nonneg _) ht).trans ((abs_im_le_norm _).trans hh)]
    rw [Function.comp_apply,hP,heq]
    rw [show (MvPolynomial.eval₂Hom ofRealHom (fun i ↦ (x i:ℂ)) Q) = (MvPolynomial.eval x Q : ℂ) from
      (MvPolynomial.map_eval₂Hom (RingHom.id ℝ) x ofRealHom Q).symm]
    exact he x hx
  have hwI : w I = z := by funext i; simpa [w,u,v,mul_comm] using re_add_im (z i)
  have HH := h herr
  rw [Function.comp_apply,hP,hwI] at HH
  change ‖f z-MvPolynomial.eval₂Hom ofRealHom z Q‖ ≤ 81*η+164*M/(r⁻¹)^5 at HH
  simpa [div_eq_mul_inv] using HH

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
