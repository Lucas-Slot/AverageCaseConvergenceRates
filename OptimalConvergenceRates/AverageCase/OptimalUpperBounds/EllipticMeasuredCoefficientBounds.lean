import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticNormalPhysicalScale
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SmallQuarticStop

/-! The harmonic and radial estimates in the normalized model control the
measured coordinates, including the affine slope in the original axes. -/

noncomputable section

open Set Metric Complex Matrix
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_measured_coefficient_bounds (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ)
    {w : Fin 12 → ℝ} (hγ : 0 < w 0) (hγ' : w 0 ≤ 1) :
    let l := realBinaryRow p 1
    let h := ellipticMeasuredHarmonics p w
    ‖ellipticHarmonicCoefficient (l.coeff 1) (l.coeff 0)‖ ≤ ‖h 0‖ ∧
    max |w 9| |w 10| ≤ ‖h 1‖ ∧ max |w 5| |w 6| ≤ ‖h 2‖ ∧
    max |w 3| |w 4| ≤ ‖h 3‖ ∧ |w 11| ≤ 2*|ellipticMeasuredRadialParameter w| := by
  intro l h
  have hi : 1 ≤ (w 0)⁻¹ := by rw [inv_eq_one_div,le_div_iff₀ hγ,one_mul]; exact hγ'
  have H (z : ℂ) : ‖z‖ ≤ ‖(((w 0)⁻¹:ℝ):ℂ)*z‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hγ.le)]
    exact le_mul_of_one_le_left (norm_nonneg _) hi
  have coord (a b : ℝ) : max |a| |b| ≤ ‖(((w 0)⁻¹:ℝ):ℂ)*ellipticHarmonicCoefficient a b‖ := by
    apply (max_le _ _).trans (H _)
    · exact Complex.abs_re_le_norm (ellipticHarmonicCoefficient a b)
    · simpa only [ellipticHarmonicCoefficient,abs_neg] using Complex.abs_im_le_norm (ellipticHarmonicCoefficient a b)
  refine ⟨H _,coord _ _,coord _ _,coord _ _,?_⟩
  have hr : -(2*(w 0)*ellipticMeasuredRadialParameter w)=w 11 := by
    dsimp [ellipticMeasuredRadialParameter]; field_simp [hγ.ne']
  calc |w 11| = 2*(w 0)*|ellipticMeasuredRadialParameter w| := by
         conv_lhs => rw [←hr]
         rw [abs_neg,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*(w 0))]
       _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hγ']) (abs_nonneg _)

theorem EllipticAngularParent.raw_expansion {f x w D τ A} (J : EllipticAngularParent f x w D τ A)
    (hd : w 2 ≠ 0) :
    HasFPowerSeriesAt (fun z ↦ f (realSlice x+z)) (vertexFrameSeries J.series ![1,0] ![w 1,w 2]) 0 := by
  have hzero : realSlice (0 : Fin 2 → ℝ)=0 := by ext i; simp [realSlice]
  have hp := vertexFrameSeries_analytic (show HasFPowerSeriesAt J.parent.f J.series (realSlice 0) from hzero.symm ▸ J.expansion)
    (![1,0]) (![w 1,w 2])
  rw [J.represents,Function.comp_assoc,elliptic_restore_chart x _ hd] at hp
  exact hp

theorem EllipticAngularParent.raw_slope_bound {f x w D τ A} (J : EllipticAngularParent f x w D τ A)
    (hγ : 0 < w 0) (hγ' : w 0 ≤ 1) (hs : |w 1| ≤ 1) (hd : |w 2| ≤ 2) (hd₀ : w 2 ≠ 0) :
    ‖WithLp.toLp 2 (slopeCoefficients (fun y ↦ realChartValue f (x+y)) 0)‖ ≤
      8*‖ellipticMeasuredHarmonics J.series w 0‖ := by
  let h := ellipticMeasuredHarmonics J.series w
  let f₀ := fun z ↦ f (realSlice x+z)
  have he : realChartValue f₀ = fun y ↦ realChartValue f (x+y) := by
    funext y
    have H : realSlice x+realSlice y=realSlice (x+y) := by ext1 i; simp [realSlice]
    exact congrArg (fun z ↦ (f z).re) H
  rw [←he,←ellipticRadius_eq_plane_norm]
  apply (ellipticRadius_le_twice_sup _).trans
  have hn : ‖slopeCoefficients (realChartValue f₀) 0‖ ≤ 4*‖h 0‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [slopeCoefficients_realChartValue_series (J.raw_expansion hd₀),elliptic_frame_raw_direction]
    let v := ellipticNormalFromRaw (w 1) (w 2) (Pi.single i 1)
    let z : ℂ := ⟨v 0,v 1⟩
    have hz : ellipticPlanePoint z = v := by ext1 j; fin_cases j <;> rfl
    have hr := (elliptic_normal_harmonic_rows J.quadratic J.cubic J.quartic z).1
    rw [hz] at hr
    have hv : ‖v‖ ≤ 2 := (elliptic_normal_from_raw_norm hs hd _).trans (by
      have hh : ‖(Pi.single i (1:ℝ) : Fin 2 → ℝ)‖ ≤ 1 := by
        apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
        intro j
        by_cases hij : i=j
        · subst j; simp
        · simp [Pi.single_eq_of_ne (Ne.symm hij)]
      linarith only [hh])
    have hzn : ‖z‖ ≤ 4 := by
      rw [←ellipticRadius_planePoint,hz]
      linarith only [ellipticRadius_le_twice_sup v,hv]
    rw [Real.norm_eq_abs,hr]
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul,mul_comm]
    exact mul_le_mul hzn (elliptic_measured_coefficient_bounds J.series hγ hγ').1 (norm_nonneg _) (by norm_num)
  linarith only [hn]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
