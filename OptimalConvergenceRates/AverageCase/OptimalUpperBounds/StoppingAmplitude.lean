import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StoppingScale
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.QuarticChartError

/-! Uniform real and complex amplitudes on the selected scale. The estimates
apply as well at a larger stopping threshold when the scale undershoots it. -/

noncomputable section

open Set Metric Complex Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem real_stopping_amplitude {n : ℕ} {R : NNReal} (hR : 0 < R) {K A t : ℝ}
    (hK : 0 ≤ K) (hA : 1 ≤ A) (ht : 0 < t) (htR : t ≤ (R:ℝ)/2)
    {f : (Fin n → ℂ) → ℂ} {p : FormalMultilinearSeries ℂ (Fin n → ℂ) ℂ}
    (hp : HasFPowerSeriesAt f p 0) (hd : DifferentiableOn ℂ f (closedBall 0 R))
    (hb : ∀ z ∈ closedBall 0 R, ‖f z‖ ≤ K*(R:ℝ)^4)
    (hj : ∀ (i : Fin 4) (v : Fin n → ℝ), ‖v‖ ≤ 1 →
      |directionalCoeff p (fun j ↦ (v j:ℂ)) i| ≤ (A*t)^(4-i.val))
    (x : Fin n → ℝ) (hx : ‖x‖ ≤ t) :
    |(f (fun j ↦ (x j:ℂ))).re| ≤ (4*A^4+2*K)*t^4 := by
  let v : Fin n → ℝ := t⁻¹ • x
  let w (j : Fin n) : ℂ := x j
  have hv : ‖v‖ ≤ 1 := by
    rw [show ‖v‖ = t⁻¹*‖x‖ by simp [v,norm_smul,Real.norm_of_nonneg ht.le]]
    exact (mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr ht.le)).trans_eq (inv_mul_cancel₀ ht.ne')
  have hw : w = (t:ℂ) • (fun j ↦ (v j:ℂ)) := by
    ext j
    simp [v,w,Pi.smul_apply,smul_eq_mul,← mul_assoc,ht.ne']
  have hw' : ‖w‖ ≤ t := (pi_norm_le_iff_of_nonneg ht.le).mpr fun j ↦ by
    simpa [w] using (norm_le_pi_norm x j).trans hx
  have hR' : 0 < (R:ℝ) := hR
  have H := directional_taylor_control hp hR hd hb w
  have he := geometric_taylor_remainder (H.2 (by linarith)) (mul_nonneg hK (by positivity)) (by positivity)
    ((div_le_iff₀ hR').mpr (by linarith)) H.1 4
  have hrem : 2*(K*(R:ℝ)^4)*(‖w‖/(R:ℝ))^4 ≤ 2*K*t^4 := by
    rw [div_pow]
    calc _ = 2*K*‖w‖^4 := by field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw' 4) (by positivity)
  have hc (i : ℕ) (hi : i ∈ range 4) : |directionalCoeff p w i| ≤ A^4*t^4 := by
    have hi' := mem_range.mp hi
    have H := hj ⟨i,hi'⟩ v hv
    rw [hw,directionalCoeff_smul,abs_mul,abs_pow,abs_of_pos ht]
    apply (mul_le_mul_of_nonneg_right H (pow_nonneg ht.le i)).trans
    change (A*t)^(4-i)*t^i ≤ A^4*t^4
    rw [mul_pow,mul_assoc,← pow_add,Nat.sub_add_cancel hi'.le]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA (Nat.sub_le ..)) (by positivity)
  have hsum : |∑ i ∈ range 4, directionalCoeff p w i| ≤ 4*(A^4*t^4) := by
    apply (abs_sum_le_sum_abs ..).trans
    simpa using sum_le_sum hc
  have hreal := (Complex.abs_re_le_norm _).trans (he.trans hrem)
  simp only [Complex.sub_re,map_sum] at hreal
  change |(f w).re-∑ i ∈ range 4, directionalCoeff p w i| ≤ _ at hreal
  have htri := abs_add_le ((f w).re-∑ i ∈ range 4, directionalCoeff p w i)
    (∑ i ∈ range 4, directionalCoeff p w i)
  rw [sub_add_cancel] at htri
  change |(f w).re| ≤ _
  linarith

/-- After normalization by the fourth power of the selected radius the family
is uniformly bounded on a complex quarter ball. -/
theorem complex_stopping_amplitude {n : ℕ} {R : NNReal} (hR : 0 < R) {K A t : ℝ}
    (hK : 0 ≤ K) (hA : 1 ≤ A) (ht : 0 < t) (htR : t ≤ (R:ℝ)/2)
    {f : (Fin n → ℂ) → ℂ} {p : FormalMultilinearSeries ℂ (Fin n → ℂ) ℂ}
    (hp : HasFPowerSeriesAt f p 0) (hf : AnalyticOnNhd ℂ f (closedBall 0 R))
    (hb : ∀ z ∈ closedBall 0 R, ‖f z‖ ≤ K*(R:ℝ)^4)
    (hre : ∀ x : Fin n → ℝ, ‖x‖ ≤ R → (f (fun j ↦ (x j:ℂ))).im = 0)
    (hj : ∀ (i : Fin 4) (v : Fin n → ℝ), ‖v‖ ≤ 1 →
      |directionalCoeff p (fun j ↦ (v j:ℂ)) i| ≤ (A*t)^(4-i.val))
    (z : Fin n → ℂ) (hz : ‖z‖ ≤ t/4) :
    ‖f z‖ ≤ (81*(4*A^4+2*K)+164*K)*t^4 := by
  let L : ℝ := R
  let g (w : Fin n → ℂ) := f ((L:ℂ) • w)
  have hL : 0 < L := hR
  have hmem (w : Fin n → ℂ) (hw : w ∈ ball 0 1) : (L:ℂ) • w ∈ closedBall 0 R := by
    rw [mem_closedBall_zero_iff,norm_smul,Complex.norm_real,Real.norm_of_nonneg hL.le]
    exact mul_le_of_le_one_right hL.le (mem_ball_zero_iff.mp hw).le
  have herr (x : Fin n → ℝ) (hx : ‖x‖ ≤ t/L) :
      ‖g (fun i ↦ (x i:ℂ))‖ ≤ (4*A^4+2*K)*t^4 := by
    have hx' : ‖L • x‖ ≤ t := by
      rw [norm_smul,Real.norm_of_nonneg hL.le,mul_comm]
      exact (le_div_iff₀ hL).mp hx
    have hh := real_stopping_amplitude hR hK hA ht htR hp
      (fun z hz ↦ (hf z hz).differentiableAt.differentiableWithinAt) hb hj (L • x) hx'
    have h := hre (L • x) (hx'.trans (by linarith [show 0 < (R:ℝ) from hR]))
    have he : (L:ℂ) • (fun i ↦ (x i:ℂ)) = fun j ↦ ((L • x) j:ℂ) := by ext j <;> simp [smul_eq_mul]
    rw [show g (fun i ↦ (x i:ℂ)) = _ from congrArg f he]
    rwa [← Complex.abs_re_eq_norm.mpr h]
  let w := ((L⁻¹:ℝ):ℂ) • z
  have hw : ‖w‖ ≤ (t/L)/4 := by
    rw [show ‖w‖ = L⁻¹*‖z‖ by simp [w,norm_smul,Real.norm_of_nonneg hL.le]]
    exact (mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hL.le)).trans_eq (by ring)
  have H := quartic_chart_error g (div_pos ht hL) ((div_le_iff₀ hL).mpr (by linarith))
    (fun w hw ↦ (hf _ (hmem w hw)).comp ((analyticAt_id (𝕜 := ℂ) (z := w)).const_smul (c := (L:ℂ))))
    (fun w hw ↦ hb _ (hmem w hw)) 0 (by simp) (η := (4*A^4+2*K)*t^4)
    (fun x hx ↦ by simpa using herr x hx) w hw
  have hw' : (L:ℂ) • w = z := by simp [w,smul_smul,hL.ne']
  simp only [g,hw',map_zero,sub_zero] at H
  apply H.trans
  change _ ≤ (81*(4*A^4+2*K)+164*K)*t^4
  have hr : t/L ≤ 1 := (div_le_one hL).mpr (by linarith)
  have he : K*L^4*(t/L)^5 = (K*t^4)*(t/L) := by field_simp <;> ring
  calc _ = 81*((4*A^4+2*K)*t^4)+164*((K*t^4)*(t/L)) := by dsimp [L] at he ⊢; linarith only [he]
       _ ≤ _ := by linarith [mul_le_of_le_one_right (mul_nonneg hK (pow_nonneg ht.le 4)) hr]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
