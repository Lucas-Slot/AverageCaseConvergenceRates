import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.LineTaylorSquares
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PolynomialChartGrowth

/-! A stopped planar residual has a globally nonnegative corrected quartic at cost
`O(r⁵)` in unit parent coordinates. -/

noncomputable section

open Set Metric Finset Complex MvPolynomial
open scoped ComplexOrder
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem planar_quartic_lower {f : (Fin 2 → ℂ) → ℂ} {M F C r : ℝ} (hM : 0 ≤ M) (hF : 0 ≤ F)
    (hC : 0 ≤ C) (hr : 0 < r) (hr' : r ≤ 1/4) (Q : MvPolynomial (Fin 2) ℝ) (hQ : Q.totalDegree ≤ 4)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) (hb : ∀ z ∈ closedBall 0 1, ‖f z‖ ≤ M^2)
    (hn : ∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1 → 0 ≤ f (fun i ↦ (x i:ℂ)))
    (hval : ∀ x : Fin 2 → ℝ, ‖x‖ ≤ r → (f (fun i ↦ (x i:ℂ))).re ≤ F^2*r^4)
    (herr : ∀ x : Fin 2 → ℝ, ‖x‖ ≤ r → |eval x Q-(f (fun i ↦ (x i:ℂ))).re| ≤ C*r^5)
    (x : Fin 2 → ℝ) :
    -(81*(C+2*(16*M)*(2*F+16*M))*r*(r^4+‖x‖^4)) ≤ eval x Q := by
  let e := (‖x‖)⁻¹ • x
  have he : ‖e‖ ≤ 1 := by by_cases hx : x = 0 <;> simp [e,norm_smul,hx]
  have hx : ‖x‖ • e = x := by by_cases hx : x = 0 <;> simp [e,smul_smul,hx]
  let w (t : ℂ) (i : Fin 2) := t*(e i:ℂ)
  have hw (t : ℂ) : ‖w t‖ ≤ ‖t‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    change ‖t*(e i:ℂ)‖ ≤ _
    rw [norm_mul,norm_real]
    exact mul_le_of_le_one_right (norm_nonneg _) ((norm_le_pi_norm e i).trans he)
  have ha (t : ℂ) : AnalyticAt ℂ w t := by
    apply Differentiable.analyticAt
    exact differentiable_pi.mpr fun i ↦ differentiable_id.mul_const _
  have wr (t : ℝ) : w (t:ℂ) = fun i ↦ ((t • e) i : ℂ) := by funext i; simp [w]
  have hnorm (t : ℝ) : ‖t • e‖ ≤ |t| := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) he
  let P := polynomialLine Q (RingHom.id ℝ) 0 e
  have hP (t : ℝ) : P.eval t = eval (t • e) Q := by
    change P.eval t = eval (fun i ↦ t*e i) Q
    simpa [P] using polynomialLine_eval Q (RingHom.id ℝ) 0 e t
  have H := stopped_line_quartic_lower (f := f ∘ w) hM hF hC hr hr' P
    ((polynomialLine_degree Q _ _ _).trans hQ)
    (fun z hz ↦ (hf _ (mem_closedBall_zero_iff.mpr ((hw _).trans (mem_closedBall_zero_iff.mp hz)))).comp (ha z))
    (fun t ht ↦ by
      change 0 ≤ f (w (t:ℂ))
      rw [wr]
      exact hn _ ((hnorm t).trans (by simpa [mem_ball_zero_iff,Real.norm_eq_abs] using (mem_ball_zero_iff.mp ht).le)))
    (fun z hz ↦ hb _ (mem_closedBall_zero_iff.mpr ((hw _).trans (mem_closedBall_zero_iff.mp hz))))
    (fun t ht ↦ by rw [Function.comp_apply,wr]; exact hval _ ((hnorm t).trans ht))
    (fun t ht ↦ by rw [hP,Function.comp_apply,wr]; exact herr _ ((hnorm t).trans ht)) ‖x‖
  rw [hP,hx] at H
  convert H using 1
  field_simp <;> ring

def quarticCorrection (K r : ℝ) : MvPolynomial (Fin 2) ℝ :=
  C (K*r)*(C (r^4)+(∑ i, X i^2)^2)

theorem quarticCorrection_degree (K r : ℝ) : (quarticCorrection K r).totalDegree ≤ 4 := by
  apply (totalDegree_mul ..).trans
  rw [totalDegree_C,zero_add]
  apply (totalDegree_add ..).trans (max_le (by rw [totalDegree_C]; decide) _)
  apply (totalDegree_pow ..).trans
  have H : (∑ i : Fin 2, (X i : MvPolynomial (Fin 2) ℝ)^2).totalDegree ≤ 2 :=
    totalDegree_finsetSum_le (fun i _ ↦ by simp)
  omega

theorem quarticCorrection_bounds {K r : ℝ} (hK : 0 ≤ K) (hr : 0 ≤ r) (x : Fin 2 → ℝ) :
    K*r*(r^4+‖x‖^4) ≤ eval x (quarticCorrection K r) ∧
      (‖x‖ ≤ r → eval x (quarticCorrection K r) ≤ 5*K*r^5) := by
  simp only [quarticCorrection,map_mul,map_add,map_pow,map_sum,eval_X,eval_C]
  let s := ∑ i, x i^2
  have hs : 0 ≤ s := sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hnorm : ‖x‖ ≤ Real.sqrt s := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr (fun i ↦ ?_)
    apply (Real.le_sqrt (norm_nonneg _) hs).mpr
    rw [Real.norm_eq_abs,sq_abs]
    exact single_le_sum (s := univ) (f := fun j ↦ x j^2) (fun _ _ ↦ sq_nonneg _) (mem_univ i)
  constructor
  · have H := pow_le_pow_left₀ (norm_nonneg _) hnorm 4
    have H' : (Real.sqrt s)^4=s^2 := by rw [show 4=2*2 by decide,pow_mul,Real.sq_sqrt hs]
    rw [H'] at H
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl H) (mul_nonneg hK hr)
  · intro hx
    have hh : s ≤ 2*r^2 := by
      calc s ≤ ∑ _i : Fin 2, r^2 := sum_le_sum (fun i _ ↦ by
             rw [← sq_abs]
             exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm x i).trans hx) 2)
           _ = _ := by simp
    have H := pow_le_pow_left₀ hs hh 2
    have h := mul_le_mul_of_nonneg_left (add_le_add (le_rfl : r^4 ≤ r^4) H) (mul_nonneg hK hr)
    change K*r*(r^4+s^2) ≤ _
    linarith

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
