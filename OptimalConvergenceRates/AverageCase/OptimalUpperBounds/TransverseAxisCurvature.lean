import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TransversePhysicalExpansion

/-! Testing the objective at the two ends of a fixed weak-axis interval
gives a lower bound for its pure quartic. Together with angular curvature
this bounds the coefficient used to normalize the transverse square. -/

noncomputable section

open Set Metric Complex Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem transverse_even_axis (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hp : HasFPowerSeriesAt P.f p 0) {S D τ : ℝ} (hS : 0 < S) (hSL : S/(P.L : ℝ) ≤ 1/8)
    (htail : P.K/(P.L : ℝ)^2 ≤ D*τ^2) :
    let c := vertexJetCoeff p
    0 ≤ c 0 0+c 0 2*S^2+c 0 4*S^4+8192*D*S^6*τ^2 := by
  intro c
  have hL : 0 < (P.L : ℝ) := P.radius_pos
  have hSL' : S ≤ (P.L : ℝ) := by have H := (div_le_iff₀ hL).mp hSL; linarith only [H,hL]
  have H (y : ℝ) (hy : |y| ≤ S) : 0 ≤ vertexTransverseConstant c y+8192*D*S^6*τ^2 := by
    let x : Fin 2 → ℝ := ![0,y]
    have hx : ‖x‖ ≤ S := by
      apply (pi_norm_le_iff_of_nonneg hS.le).mpr
      intro i; fin_cases i
      · change ‖(0 : ℝ)‖ ≤ S
        rw [norm_zero]; exact hS.le
      · exact hy
    have he := transverse_physical_expansion P hp hS hSL x hx
    have hn := (Complex.nonneg_iff.mp (P.family.nonnegative x (hx.trans hSL'))).1
    change 0 ≤ (P.f (realSlice x)).re at hn
    rw [he,transverse_line_real,transverse_constant_real,add_re,add_re,ofReal_re,ofReal_re] at hn
    have hl : transverseLineRestriction c (x 0) (x 1)=0 := by
      change transverseLineRestriction c 0 y=0
      simp [transverseLineRestriction]
    change 0 ≤ transverseLineRestriction c (x 0) (x 1)+vertexTransverseConstant c y+
      (transversePhysicalTail p S (realSlice x)).re at hn
    rw [hl,zero_add] at hn
    have hw := ((transverse_tail_disk (p := p) hS).1 _ ((norm_realSlice_le x).trans hx)).trans
      (vertexSixthRemainder_bound P hp hS hSL)
    rw [mul_div_assoc] at hw
    nlinarith only [hn,(le_abs_self _).trans ((abs_re_le_norm _).trans hw),
      mul_le_mul_of_nonneg_right htail (by positivity : 0 ≤ 8192*S^6)]
  have HP := H S (by rw [abs_of_pos hS])
  have HN := H (-S) (by rw [abs_neg,abs_of_pos hS])
  simp only [vertexTransverseConstant,sum_range_succ,sum_range_zero] at HP HN
  norm_num at HP HN
  linarith only [HP,HN]

theorem transverse_positive_curvature (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hp : HasFPowerSeriesAt P.f p 0) {S D τ κ : ℝ} (hD : 0 ≤ D) (hS : 1 ≤ S) (hSL : S/(P.L : ℝ) ≤ 1/8)
    (htail : P.K/(P.L : ℝ)^2 ≤ D*τ^2) (hSκ : 32*D ≤ κ*S^2) (hSτ : 131072*D*S^2*τ^2 ≤ κ) :
    let c := vertexJetCoeff p
    c 0 0 ≤ D → c 0 2 ≤ D → κ ≤ 2*c 2 2-4*c 0 4 → κ/4 ≤ c 2 2 := by
  intro c h₀ h₂ hc
  have HS := zero_lt_one.trans_le hS
  have H := transverse_even_axis P hp HS hSL htail
  change 0 ≤ c 0 0+c 0 2*S^2+c 0 4*S^4+8192*D*S^6*τ^2 at H
  have hquart : -κ/8 ≤ c 0 4 := by
    apply le_of_mul_le_mul_right (a := S^4) _ (by positivity)
    nlinarith only [H,h₀,mul_le_mul_of_nonneg_right h₂ (sq_nonneg S),
      mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) hS) hD,
      mul_le_mul_of_nonneg_right hSκ (sq_nonneg S),
      mul_le_mul_of_nonneg_right hSτ (pow_nonneg HS.le 4)]
  linarith only [hquart,hc]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
