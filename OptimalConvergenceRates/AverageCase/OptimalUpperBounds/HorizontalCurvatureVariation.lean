import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalCurvatureBidisk

/-! Transverse variation of the prepared quartic at its vertical curvature scale. -/

noncomputable section

open Set Metric
open scoped ComplexOrder

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private theorem horizontal_base_value {a : Fin 4 → ℂ} {c D : ℝ} {r : Fin 4 → ℂ}
    (hr : ∀ i, dist (c:ℂ) (r i) ≤ D) (he : ∀ z, horizontalMonicValue a z = ∏ i, (z-r i))
    {x : ℂ} (hx : ‖x‖ ≤ D) : ‖horizontalMonicValue a ((c:ℂ)+x)‖ ≤ 16*D^4 := by
  rw [he,norm_prod]
  have h (i : Fin 4) : ‖(c:ℂ)+x-r i‖ ≤ 2*D := by
    rw [show (c:ℂ)+x-r i = ((c:ℂ)-r i)+x by ring]
    apply (norm_add_le _ _).trans
    rw [← dist_eq_norm]
    linarith only [hr i,hx]
  have H := Finset.prod_le_prod₀ (s:=Finset.univ) (fun i _ ↦ norm_nonneg ((c:ℂ)+x-r i)) (fun i _ ↦ h i)
  norm_num [mul_pow] at H ⊢
  exact H

/-- At horizontal root radius D and curvature scale B, the effective transverse
displacement of the coefficients is J B. -/
theorem horizontal_curvature_value_variation {a : ℂ → Fin 4 → ℂ} {c D B J : ℝ}
    (ha : AnalyticOnNhd ℂ a (ball 0 1)) (hB : ∀ y : ℂ, ‖y‖ ≤ 1 → ∀ i, ‖a y i‖ ≤ 1)
    (hn : ∀ x y : ℝ, |x| ≤ 3/4 → |y| ≤ 1/2 → 0 ≤ horizontalMonicValue (a y) x)
    (hc : |c| ≤ 1/2) (hD : 0 < D) (hD₁ : D ≤ 1) (hDB : D ≤ B) (hJ : J ≤ 1/4)
    (hJB : J ≤ B) {r : Fin 4 → ℂ} (hr : ∀ i, dist (c:ℂ) (r i) ≤ D)
    (he : ∀ z, horizontalMonicValue (a 0) z = ∏ i, (z-r i))
    {p : FormalMultilinearSeries ℂ ℂ ℂ} (hp : HasFPowerSeriesAt (fun y ↦ horizontalMonicValue (a y) c) p 0)
    (hcurv : (p.coeff 2).re ≤ B^2) {x y : ℂ} (hx : ‖x‖ ≤ D) (hy : ‖y‖ ≤ J) :
    ‖horizontalMonicValue (a y) ((c:ℂ)+x)-horizontalMonicValue (a 0) ((c:ℂ)+x)‖ ≤
      4000000000*((J*B)*D^2+(J*B)^2) := by
  have hJ₀ := (norm_nonneg y).trans hy
  have hB₀ := hD.trans_le hDB
  by_cases hlarge : 1/8 ≤ B
  · have H := horizontal_prepared_value_variation ha hB hn hc hD hD₁ hJ hr he hx hy
    have H₁ := mul_le_mul_of_nonneg_right (show 1 ≤ 8*B by linarith only [hlarge])
      (mul_nonneg hJ₀ (sq_nonneg D))
    have H₂ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (show 1 ≤ 8*B by linarith only [hlarge]) 2)
      (sq_nonneg J)
    nlinarith only [H,H₁,H₂,mul_nonneg (mul_nonneg hJ₀ hB₀.le) (sq_nonneg D),sq_nonneg (J*B)]
  have hB₁ : 2*B ≤ 1/4 := by linarith only [hlarge]
  have hBnorm : ‖(B:ℂ)‖ = B := by simp [Real.norm_of_nonneg hB₀.le]
  let φ (z : ℂ × ℂ) : ℂ × ℂ := ((B:ℂ)*z.1,(B:ℂ)*z.2)
  let F (z : ℂ × ℂ) := horizontalTranslatedMonic a c (φ z)
  have bd {z : ℂ × ℂ} (hz : z ∈ closedBall 0 2) : ‖(φ z).1‖ ≤ 2*B ∧ ‖(φ z).2‖ ≤ 2*B := by
    have hz' := mem_closedBall_zero_iff.mp hz
    dsimp only [φ]
    rw [norm_mul,norm_mul,hBnorm]
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_left ((le_max_left .. : ‖z.1‖ ≤ ‖z‖).trans hz') hB₀.le]
    · nlinarith only [mul_le_mul_of_nonneg_left ((le_max_right .. : ‖z.2‖ ≤ ‖z‖).trans hz') hB₀.le]
  have hF : AnalyticOnNhd ℂ F (closedBall 0 2) := by
    intro z hz
    have hz' := bd hz
    have hs : (φ z) ∈ closedBall 0 (1/2) := mem_closedBall_zero_iff.mpr
      (max_le (by linarith only [hz'.1,hB₁]) (by linarith only [hz'.2,hB₁]))
    exact (horizontalTranslatedMonic_analytic ha c _ hs).comp (f:=φ)
      ((analyticAt_const.mul ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt z)).prod
        (analyticAt_const.mul ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt z)))
  have bound (z : ℂ × ℂ) (hz : z ∈ closedBall 0 2) : ‖F z‖ ≤ 320000000*B^4 := by
    have hz' := bd hz
    apply (horizontal_curvature_scale_bidisk ha hB hn hc (by positivity : 0 < 2*B) hB₁
      (by linarith only [hDB,hB₀]) hr he hp (by nlinarith only [hcurv,sq_nonneg B]) _ _ hz'.1 hz'.2).trans_eq
    ring
  have hδ : 0 < D/B := div_pos hD hB₀
  have hδ₁ : D/B ≤ 1 := (div_le_one hB₀).mpr hDB
  have xbound (v : ℝ) (hv : v = 0 ∨ v = D/B) : |B*v| ≤ D := by
    rcases hv with rfl | rfl
    · simpa using hD.le
    · rw [show B*(D/B) = D by field_simp,abs_of_pos hD]
  have hpos (v : ℝ) (hv : v = 0 ∨ v = D/B) : NonnegativeDiameter (fun w ↦ F (v,w)) 1 := by
    intro w hw
    have hw' : |w| ≤ 1 := by simpa [Complex.norm_real,Real.norm_eq_abs] using (mem_ball_zero_iff.mp hw).le
    have hwB : |B*w| ≤ B := by rw [abs_mul,abs_of_pos hB₀]; exact mul_le_of_le_one_right hB₀.le hw'
    simpa [F,φ,horizontalTranslatedMonic] using hn (c+B*v) (B*w)
      (by linarith only [abs_add_le c (B*v),xbound v hv,hc,hDB,hB₁]) (by linarith only [hwB,hB₁])
  have small (v : ℝ) (hv : v = 0 ∨ v = D/B) : ‖F (v,0)‖ ≤ (16*B^4)*(D/B)^4 := by
    have hxv : ‖(B:ℂ)*(v:ℂ)‖ ≤ D := by
      rw [← Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs]
      exact xbound v hv
    have H := horizontal_base_value hr he hxv
    simp only [F,φ,horizontalTranslatedMonic,mul_zero]
    apply H.trans_eq
    field_simp
  have H := horizontal_cluster_complex_variation (F:=F) (A:=16*B^4) (M:=320000000*B^4)
    (δ:=D/B) (L:=1) (J:=J/B) (by positivity) (by positivity) hδ hδ₁ (by norm_num)
    (by simpa using hδ₁) ((div_le_one hB₀).mpr hJB) hF bound hpos small
    (x/(B:ℂ)) (y/(B:ℂ)) (by rw [norm_div,hBnorm,one_mul]; exact div_le_div_of_nonneg_right hx hB₀.le)
    (by rw [norm_div,hBnorm]; exact div_le_div_of_nonneg_right hy hB₀.le)
  have cancel (t : ℂ) : (B:ℂ)*(t/B) = t := by field_simp
  simp only [F,φ,horizontalTranslatedMonic,cancel,mul_zero] at H
  apply H.trans
  rw [show (4*(16*B^4)+2*(320000000*B^4)+
      (2*(4*(16*B^4)+2*(320000000*B^4))+320000000*B^4)*1+320000000*B^4*1^2)*
      (D/B)^2*(J/B)+320000000*B^4*(J/B)^2 =
      2560000192*(J*B)*D^2+320000000*(J*B)^2 by field_simp <;> ring]
  nlinarith only [mul_nonneg (mul_nonneg hJ₀ hB₀.le) (sq_nonneg D),sq_nonneg (J*B)]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
