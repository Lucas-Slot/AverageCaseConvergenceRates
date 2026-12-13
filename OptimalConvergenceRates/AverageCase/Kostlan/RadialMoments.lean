import OptimalConvergenceRates.AverageCase.Kostlan.RadialDecomposition
import OptimalConvergenceRates.AverageCase.Kostlan.Moments
import OptimalConvergenceRates.AverageCase.Kostlan.PoleJetCoordinates

/-! Transport of the Gaussian angular law and positive radial constants. -/

noncomputable section

open MeasureTheory Set
namespace OptimalConvergenceRates.AverageCase.Kostlan

theorem standardToForm_direction {n D : ℕ} (z : StandardCoeff n D) :
    standardToForm (‖z‖⁻¹ • z) = (standardToForm z).bwNormalize := by
  rw [Form.bwNormalize_eq_inv_smul, bwNorm_standardToForm]
  funext a
  change _ * (‖z‖⁻¹ * z a) = ‖z‖⁻¹ * (_ * z a)
  ring

theorem integral_law_eq_standard {n D : ℕ} {f : Form n D → ℝ} (hf : Measurable f) :
    ∫ G, f G ∂law n D = ∫ z, f (standardToForm z) ∂standardLaw n D := by
  rw [← lawFromStandard_eq_law, lawFromStandard, integral_map measurable_standardToForm.aemeasurable
    hf.aestronglyMeasurable]

theorem nonempty_monomialIndex {n : ℕ} (hn : 0 < n) (D : ℕ) : Nonempty (MonomialIndex n D) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact ⟨poleValueIndex j D⟩

theorem integral_law_normalized_mul_radius {n D : ℕ} (hn : 0 < n)
    {f : Form n D → ℝ} (hf : Measurable f) {w : ℝ → ℝ} (hw : Measurable w) :
    ∫ G, f G.bwNormalize * w G.bwNorm ∂law n D =
      (∫ G, f G.bwNormalize ∂law n D) * ∫ G, w G.bwNorm ∂law n D := by
  letI := nonempty_monomialIndex hn D
  rw [integral_law_eq_standard (f := fun G ↦ f G.bwNormalize * w G.bwNorm) ((hf.comp Form.measurable_bwNormalize).mul
    (hw.comp Form.measurable_bwNorm)), integral_law_eq_standard (f := fun G ↦ f G.bwNormalize) (hf.comp Form.measurable_bwNormalize),
    integral_law_eq_standard (f := fun G ↦ w G.bwNorm) (hw.comp Form.measurable_bwNorm)]
  simpa only [Function.comp_apply, standardToForm_direction, bwNorm_standardToForm] using
    integral_stdGaussian_angular_mul_radial (fun z : StandardCoeff n D ↦ f (standardToForm z)) w

def radiusAnnulus (n D : ℕ) : Set (Form n D) := Form.bwNorm ⁻¹' Icc 1 2

theorem measurableSet_radiusAnnulus (n D : ℕ) : MeasurableSet (radiusAnnulus n D) :=
  Form.measurable_bwNorm measurableSet_Icc

def annularMeanRadius (n D : ℕ) : ℝ := ∫ G in radiusAnnulus n D, G.bwNorm ∂law n D

theorem annularMeanRadius_pos {n : ℕ} (hn : 0 < n) (D : ℕ) : 0 < annularMeanRadius n D := by
  letI := nonempty_monomialIndex hn D
  let U : Set (Form n D) := Form.bwNorm ⁻¹' Ioo 1 2
  have ho : IsOpen U := isOpen_Ioo.preimage Form.continuous_bwNorm
  obtain ⟨z,hz⟩ := exists_norm_eq (StandardCoeff n D) (by norm_num : 0 ≤ (3/2:ℝ))
  have hU : U.Nonempty := by
    refine ⟨standardToForm z, ?_⟩
    change 1 < (standardToForm z).bwNorm ∧ (standardToForm z).bwNorm < 2
    rw [bwNorm_standardToForm, hz]
    norm_num
  have hac : (volume : Measure (Form n D)) ≪ law n D := by
    rw [law_eq_withDensity]
    exact withDensity_absolutelyContinuous' continuous_coefficientDensity.measurable.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun G ↦ (ENNReal.ofReal_pos.mpr (coefficientDensity_pos G)).ne')
  have hp : 0 < law n D U := pos_iff_ne_zero.mpr fun h ↦ (ho.measure_pos volume hU).ne' (hac h)
  have ha : 0 < (law n D).real (radiusAnnulus n D) :=
    ENNReal.toReal_pos (hp.trans_le (measure_mono (preimage_mono Ioo_subset_Icc_self))).ne' (measure_ne_top (law n D) _)
  have he := setIntegral_mono_on (μ := law n D) (integrable_const (1:ℝ)).integrableOn
    (integrable_bwNorm n D).integrableOn (measurableSet_radiusAnnulus n D) (fun _ hx ↦ hx.1)
  apply ha.trans_le
  simpa only [setIntegral_const, smul_eq_mul, mul_one, annularMeanRadius] using he

theorem annularMeanRadius_le_meanRadius (n D : ℕ) : annularMeanRadius n D ≤ meanRadius n D :=
  setIntegral_le_integral (integrable_bwNorm n D) (ae_of_all _ Form.bwNorm_nonneg)

theorem meanRadius_pos {n : ℕ} (hn : 0 < n) (D : ℕ) : 0 < meanRadius n D :=
  (annularMeanRadius_pos hn D).trans_le (annularMeanRadius_le_meanRadius n D)

theorem law_zeroRadius {n : ℕ} (hn : 0 < n) (D : ℕ) :
    law n D {G : Form n D | G.bwNorm = 0} = 0 := by
  letI := nonempty_monomialIndex hn D
  have he : {G : Form n D | G.bwNorm = 0} = {0} := by
    ext G
    change G.bwNorm = 0 ↔ G = 0
    rw [Form.bwNorm_eq_norm_formToStandard, norm_eq_zero]
    constructor
    · intro h
      rw [← standardToForm_formToStandard G, h]
      funext a
      simp [standardToForm]
    · rintro rfl
      ext a
      simp [formToStandard]
  rw [he, law_eq_withDensity]
  exact withDensity_absolutelyContinuous _ _ (measure_singleton (0 : Form n D))

end OptimalConvergenceRates.AverageCase.Kostlan
