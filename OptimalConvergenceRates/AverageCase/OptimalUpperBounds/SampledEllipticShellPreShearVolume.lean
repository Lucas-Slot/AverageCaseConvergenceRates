import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellPreShear

/-! # Chart volume with the two true center equations measured before the shear -/

noncomputable section
open Set Metric MeasureTheory Matrix
open scoped ENNReal
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- The noncubic rows use the normal quartic frame. The cubic uses the fixed
pre-shear frame `p`, so its two trace widths are measured in the same frame
as the two true center equations. -/
def ellipticPreShearChart (v : (Fin 3 → ℝ) × (Fin 12 → ℝ)) (i : Fin 12) : ℝ :=
  if hi : 3 ≤ i.val ∧ i.val < 7 then
    ((ellipticCubicShear (v.1 0) (v.1 1) (v.1 2) * ellipticCubicBasis).mulVec
      ![v.2 5,v.2 6,v.2 7,v.2 8]) ⟨i.val-3,by omega⟩
  else ellipticNonlinearJetChart v.2 i

theorem contDiff_ellipticPreShearChart : ContDiff ℝ 1 ellipticPreShearChart := by
  apply contDiff_pi.mpr
  intro i
  by_cases hi : 3 ≤ i.val ∧ i.val < 7
  · fin_cases i <;> simp_all [ellipticPreShearChart,ellipticCubicShear,ellipticCubicBasis,
      Matrix.mulVec,Matrix.mul_apply,dotProduct,Fin.sum_univ_succ] <;> fun_prop
  · simp only [ellipticPreShearChart,dif_neg hi]
    exact ((contDiff_pi.mp contDiff_ellipticNonlinearJetChart) i).comp contDiff_snd

/-- The nonlinear Jacobian bound is uniform over bounded fixed pre-shear frames. -/
private theorem elliptic_pre_shear_image_le (D : ℝ) : ∃ J : ℝ, 0 < J ∧
    ∀ p : Fin 3 → ℝ, ‖p‖ ≤ D → ∀ S : Set (Fin 12 → ℝ), MeasurableSet S → S ⊆ closedBall 0 D →
    volume ((fun w ↦ ellipticPreShearChart (p,w)) '' S) ≤ ENNReal.ofReal J * volume S := by
  let ι := ContinuousLinearMap.inr ℝ (Fin 3 → ℝ) (Fin 12 → ℝ)
  let F := ellipticPreShearChart
  let J (z : (Fin 3 → ℝ) × (Fin 12 → ℝ)) := (fderiv ℝ F z).comp ι
  have hf : ContDiff ℝ 1 F := contDiff_ellipticPreShearChart
  have hc : Continuous (fun z ↦ (J z).det) := ContinuousLinearMap.continuous_det.comp
    ((hf.continuous_fderiv one_ne_zero).clm_comp continuous_const)
  obtain ⟨K,hK⟩ := ((isCompact_closedBall (0 : Fin 3 → ℝ) D).prod
    (isCompact_closedBall (0 : Fin 12 → ℝ) D)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 1 K,zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro p hp S hS hSD
  have hD (x : Fin 12 → ℝ) : HasFDerivAt (fun w ↦ F (p,w)) (J (p,x)) x :=
    (hf.differentiable one_ne_zero (p,x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right p x)
  calc
    _ ≤ ∫⁻ x in S, ENNReal.ofReal |(J (p,x)).det| ∂volume :=
      addHaar_image_le_lintegral_abs_det_fderiv volume hS fun x _ ↦ (hD x).hasFDerivWithinAt
    _ ≤ ∫⁻ _ in S, ENNReal.ofReal (max 1 K) ∂volume := by
      apply setLIntegral_mono' hS
      intro x hx
      exact ENNReal.ofReal_le_ofReal ((hK (p,x) ⟨mem_closedBall_zero_iff.mpr hp,hSD hx⟩).trans (le_max_right ..))
    _ = _ := setLIntegral_const _ _

/-- The two pre-shear trace slots still cost exactly two powers of the
center-thickening width, independent of the angular shear error. -/
theorem elliptic_pre_shear_chart_volume (D : ℝ) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : Fin 3 → ℝ, ‖p‖ ≤ D → ∀ w₄ w₃ δ w₂ a : ℝ,
      0 ≤ w₄ → 0 ≤ w₃ → 0 ≤ δ → 0 ≤ w₂ → 0 ≤ a →
      volume ((fun w ↦ ellipticPreShearChart (p,w)) '' (closedBall 0 D ∩
        rectangularBox (ellipticNonlinearWidths D w₄ w₃ δ w₂ a))) ≤
        ENNReal.ofReal (C * w₄^2 * w₃^2 * δ^2 * w₂^2 * a) := by
  obtain ⟨J,hJ,H⟩ := elliptic_pre_shear_image_le D
  refine ⟨J*2^12*D^3,by positivity,?_⟩
  intro p hp w₄ w₃ δ w₂ a h₄ h₃ hδ h₂ ha
  let w := ellipticNonlinearWidths D w₄ w₃ δ w₂ a
  have hw (i) : 0 ≤ w i := by fin_cases i <;> simp [w,ellipticNonlinearWidths] <;> positivity
  have hm : volume (rectangularBox w) = ENNReal.ofReal (∏ i, (2 * w i)) := by
    rw [← rectangularBox_volume w hw]
    symm
    apply ofReal_measureReal
    exact (isCompact_Icc.measure_lt_top).ne
  calc
    _ ≤ ENNReal.ofReal J * volume (closedBall 0 D ∩ rectangularBox w) :=
      H p hp _ (measurableSet_closedBall.inter measurableSet_Icc) inter_subset_left
    _ ≤ ENNReal.ofReal J * volume (rectangularBox w) := mul_le_mul_right (measure_mono inter_subset_right) _
    _ = _ := by
      rw [hm,← ENNReal.ofReal_mul hJ.le]
      congr 1
      simp [Fin.prod_univ_succ,w,ellipticNonlinearWidths]
      <;> ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
