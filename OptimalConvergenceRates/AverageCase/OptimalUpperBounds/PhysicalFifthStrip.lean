import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalFifth
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ReciprocalMean

/-! Conditional volume of the affine mixed fourth/fifth strip, allowing a translated
zero of its slope and an arbitrary measurable intercept. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem physical_fifth_strip_area {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (u₀ : ℝ) (s b : ℝ → ℝ) (hs : Measurable s) (hb : Measurable b)
    (hslope : ∀ u ∈ Icc (-B) B, |u-u₀| ≤ |s u|) :
    let μ := (volume : Measure ℝ).restrict (Icc (-B) B)
    (μ.prod μ) {z : ℝ × ℝ | |s z.1 * z.2 + b z.1| ≤ ε} ≤
      ENNReal.ofReal ((2*max 1 B)*ε*(2*B+2*Real.log ε⁻¹)) := by
  intro μ
  let E := {z : ℝ × ℝ | |s z.1 * z.2 + b z.1| ≤ ε}
  let K := 2*max 1 B
  let H (u : ℝ) := K*(ε*(max ε |u-u₀|)⁻¹)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hK₂ : 2 ≤ K := by dsimp [K]; linarith [le_max_left 1 B]
  have hE : MeasurableSet E := measurableSet_le
    (continuous_abs.measurable.comp (((hs.comp measurable_fst).mul measurable_snd).add (hb.comp measurable_fst)))
    measurable_const
  have hInt : Integrable H μ := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    apply Continuous.continuousOn
    dsimp [H]
    exact continuous_const.mul (continuous_const.mul
      ((continuous_const.max (continuous_id.sub continuous_const).abs).inv₀ (fun u ↦
        (hε.trans_le (le_max_left ..)).ne')))
  have hnon (u) : 0 ≤ H u := by dsimp [H]; positivity
  have hsec (u) (hu : u ∈ Icc (-B) B) : μ (Prod.mk u ⁻¹' E) ≤ ENNReal.ofReal (H u) := by
    by_cases h : |u-u₀| ≤ ε
    · have hH : H u = K := by simp [H,max_eq_left h,hε.ne']
      rw [hH]
      apply (measure_mono (subset_univ _)).trans
      rw [show μ = volume.restrict (Icc (-B) B) from rfl, Measure.restrict_apply_univ,Real.volume_Icc]
      exact ENNReal.ofReal_le_ofReal (by dsimp [K]; linarith [le_max_right 1 B])
    · have ht : 0 < |u-u₀| := hε.trans (lt_of_not_ge h)
      have hs' : 0 < |s u| := ht.trans_le (hslope u hu)
      let c := -(b u / s u)
      let r := ε/|s u|
      have hi : Prod.mk u ⁻¹' E ⊆ Icc (c-r) (c+r) := by
        intro y hy
        change |s u*y+b u| ≤ ε at hy
        have hne := abs_pos.mp hs'
        have hEq : y-c = (s u*y + b u)/s u := by dsimp [c]; field_simp; ring
        have H' : |y-c| ≤ r := by rw [hEq,abs_div]; exact div_le_div_of_nonneg_right hy hs'.le
        have hh := abs_le.mp H'
        exact ⟨by linarith, by linarith⟩
      apply ((Measure.restrict_le_self (μ := (volume : Measure ℝ)) (s := Icc (-B) B)) _).trans
      apply (measure_mono hi).trans
      rw [Real.volume_Icc]
      apply ENNReal.ofReal_le_ofReal
      have hh : r ≤ ε/|u-u₀| := div_le_div_of_nonneg_left hε.le ht (hslope u hu)
      change c+r-(c-r) ≤ K*(ε*(max ε |u-u₀|)⁻¹)
      rw [max_eq_right (lt_of_not_ge h).le,← div_eq_mul_inv]
      linarith [mul_le_mul_of_nonneg_right hK₂ (by positivity : 0 ≤ ε/|u-u₀|)]
  rw [Measure.prod_apply hE]
  apply (lintegral_mono_ae ((ae_restrict_mem (μ := volume) measurableSet_Icc).mono hsec)).trans
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ hnon)]
  apply ENNReal.ofReal_le_ofReal
  change (∫ u in Icc (-B) B, K*(ε*(max ε |u-u₀|)⁻¹)) ≤ _
  rw [integral_const_mul]
  simpa only [K,mul_assoc] using mul_le_mul_of_nonneg_left (affine_strip_mean hε hε₁ hB u₀) hK

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
