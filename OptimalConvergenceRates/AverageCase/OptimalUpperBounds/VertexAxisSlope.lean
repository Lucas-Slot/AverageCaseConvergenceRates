import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexTerminalImage

/-! Real positivity controls the longitudinal slope by the square root of
the height, using the value and the first-order error on the actual axis. -/

noncomputable section
open Set Metric Complex Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem vertex_axis_slope (d : VertexPencilData) (ht : 0 < d.t) (ht' : d.t ≤ 1) (hC : ‖d.C‖ ≤ 1)
    (hm : d.C (0,0) = d.t^2) (hl : d.C (1,0) = 2*d.l)
    (hE : ‖d.E‖ ≤ d.t) (h₀ : ‖wienerVertical d.E‖ ≤ d.t^2)
    (hn : ∀ x : ℝ, |x| ≤ 1/2 → 0 ≤ (wienerEval d.series (x,0)).re) : |d.l| ≤ 4*d.t := by
  have he₀ : |d.E (0,0)| ≤ d.t^2 := by
    rw [← wienerRow_coefficient _ 0 0,wienerRow_zero]
    exact (lp.norm_apply_le_norm one_ne_zero _ _).trans h₀
  have htest (x : ℝ) (hx : |x| ≤ 1/2) :
      0 ≤ d.t^2+2*d.l*x+2*x^2+d.t^2+2*d.t*|x| := by
    have hz : ‖(x : ℂ)‖ ≤ 1/2 := by simpa using hx
    have hw : ‖((x : ℂ),(0 : ℂ))‖ ≤ 1 := max_le (hz.trans (by norm_num)) (by simp)
    have hprofile := wiener_horizontal_remainder d.C hz 2
    have herror := wiener_horizontal_remainder d.E hz 1
    simp only [sum_range_succ,sum_range_zero,pow_zero,pow_one,mul_one,zero_add,hm,hl,
      Complex.norm_real,Real.norm_eq_abs,sq_abs] at hprofile herror
    have hc := (abs_le.mp ((abs_re_le_norm _).trans hprofile)).2
    have he := (abs_le.mp ((abs_re_le_norm _).trans herror)).2
    simp [sub_re,add_re,← ofReal_mul] at hc he
    rw [← Complex.ofReal_pow, Complex.ofReal_re] at hc
    have hval := hn x hx
    rw [← wienerCharacter_eval _ hw,VertexPencilData.series,vertexPencil] at hval
    simp only [map_add,map_smul] at hval
    have mon (i j : ℕ) : wienerCharacter ((x : ℂ),0) hw (seriesMonomial (i,j)) =
      (x : ℂ)^i*(0 : ℂ)^j := coefficientSeriesLift_monomial ..
    simp [mon,wienerCharacter_eval] at hval
    nlinarith only [hval,hc,he,le_abs_self (d.E (0,0)),he₀,mul_le_mul_of_nonneg_right hC (sq_nonneg x),
      mul_le_mul_of_nonneg_right hE (abs_nonneg x)]
  have hpos : |d.t/2| ≤ 1/2 := by rw [abs_of_nonneg (by positivity)]; linarith
  have hneg : |-(d.t/2)| ≤ 1/2 := by rwa [abs_neg]
  have h₁ := htest _ hpos
  have h₂ := htest _ hneg
  rw [abs_neg] at h₂
  rw [abs_of_nonneg (by positivity : 0 ≤ d.t/2)] at h₁ h₂
  apply abs_le.mpr
  constructor
  · apply (le_of_mul_le_mul_right _ ht)
    nlinarith only [h₁,sq_nonneg d.t]
  · apply (le_of_mul_le_mul_right _ ht)
    nlinarith only [h₂,sq_nonneg d.t]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
