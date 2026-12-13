import OptimalConvergenceRates.AverageCase.UpperBounds.GaussianWeightedBlock
import OptimalConvergenceRates.AverageCase.UpperBounds.KostlanChartMatrixLaw

/-!
# Gaussian integral coordinates adapted to a chart point

Kostlan expectation can be evaluated in the orthogonal coefficient frame adapted to any
fixed rational-chart point and then in Mathlib's raw finite product of standard Gaussians.
-/

open Finset MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan

theorem lintegral_law_eq_chartRotatedForm
    {d D : ℕ} {sign : ℝ} (hsign : sign ^ 2 = 1)
    (u : Fin d → ℝ) {F : Form (d + 1) D → ENNReal}
    (hF : Measurable F) :
    (∫⁻ G, F G ∂(law (d + 1) D)) =
      ∫⁻ z, F (chartRotatedForm hsign u z) ∂(standardLaw (d + 1) D) := by
  rw [← lawFromStandard_eq_law]
  unfold lawFromStandard
  rw [lintegral_map hF measurable_standardToForm]
  let Q := stereographicRotation hsign u
  calc
    (∫⁻ z, F (standardToForm z) ∂standardLaw (d + 1) D) =
        ∫⁻ z, F (standardToForm z)
          ∂Measure.map (coefficientRotation (D := D) Q)
            (standardLaw (d + 1) D) := by
      rw [map_coefficientRotation_standardLaw Q]
    _ = ∫⁻ z, F (standardToForm (coefficientRotation (D := D) Q z))
          ∂standardLaw (d + 1) D := by
      simpa only [Function.comp_apply] using
        (lintegral_map (hF.comp measurable_standardToForm)
          (coefficientRotation (D := D) Q).continuous.measurable :
          (∫⁻ z, F (standardToForm z)
              ∂Measure.map (coefficientRotation (D := D) Q)
                (standardLaw (d + 1) D)) =
            ∫⁻ z, F (standardToForm
              (coefficientRotation (D := D) Q z))
                ∂standardLaw (d + 1) D)
    _ = ∫⁻ z, F (chartRotatedForm hsign u z)
          ∂standardLaw (d + 1) D := by rfl

theorem lintegral_law_eq_chartRotatedForm_pi
    {d D : ℕ} {sign : ℝ} (hsign : sign ^ 2 = 1)
    (u : Fin d → ℝ) {F : Form (d + 1) D → ENNReal}
    (hF : Measurable F) :
    (∫⁻ G, F G ∂(law (d + 1) D)) =
      ∫⁻ x : Kostlan.MonomialIndex (d + 1) D → ℝ,
        F (chartRotatedForm hsign u (WithLp.toLp 2 x))
        ∂(Measure.pi fun _ ↦ ProbabilityTheory.gaussianReal 0 1) := by
  rw [lintegral_law_eq_chartRotatedForm hsign u hF]
  change (∫⁻ z, F (chartRotatedForm hsign u z)
    ∂ProbabilityTheory.stdGaussian (StandardCoeff (d + 1) D)) = _
  rw [← ProbabilityTheory.map_pi_eq_stdGaussian]
  exact lintegral_map
    (hF.comp
      (continuous_standardToForm.comp
        ((coefficientRotation (D := D)
          (stereographicRotation hsign u)).continuous)).measurable)
    (WithLp.measurable_toLp 2 _)

@[simp]
theorem removePoleValue_eq_update_zero {d D : ℕ}
    (z : StandardCoeff (d + 1) D) :
    removePoleValue z =
      WithLp.toLp 2 (Function.update z.ofLp (poleValueIndex d D) 0) := by
  ext a
  by_cases ha : a = poleValueIndex d D
  · subst a
    simp
  · simp [removePoleValue, poleValueBasis, ha]

theorem norm_update_value_le {d D : ℕ}
    (z : StandardCoeff (d + 1) D) (r : ℝ) :
    ‖WithLp.toLp 2
        (Function.update z.ofLp (poleValueIndex d D) r)‖ ≤
      ‖removePoleValue z‖ + |r| := by
  let w : StandardCoeff (d + 1) D :=
    WithLp.toLp 2 (Function.update z.ofLp (poleValueIndex d D) r)
  have hw : w = removePoleValue z + r • poleValueBasis d D := by
    rw [← removePoleValue_add_value w]
    simp [w]
  rw [show WithLp.toLp 2
    (Function.update z.ofLp (poleValueIndex d D) r) = w by rfl, hw]
  calc
    ‖removePoleValue z + r • poleValueBasis d D‖ ≤
        ‖removePoleValue z‖ + ‖r • poleValueBasis d D‖ := norm_add_le _ _
    _ = ‖removePoleValue z‖ + |r| := by
      rw [norm_smul, Real.norm_eq_abs]
      simp [poleValueBasis]

theorem chartGradient_norm_chartRotatedForm
    {d D : ℕ} (hD : 0 < D) {sign : ℝ} (hsign : sign ^ 2 = 1)
    (u : Fin d → ℝ) (z : StandardCoeff (d + 1) D) :
    Kostlan.euclideanNorm
        (chartGradient sign (chartRotatedForm hsign u z) u) =
      chartScale u * Real.sqrt D *
        Kostlan.euclideanNorm (fun a ↦ z (poleLinearIndex d D hD a)) := by
  have habsSign : |sign| = 1 := by
    have hsquare : |sign| ^ 2 = 1 := by simpa [sq_abs] using congrArg abs hsign
    nlinarith [abs_nonneg sign]
  have habsPow : |sign ^ (D - 1)| = 1 := by
    rw [abs_pow, habsSign, one_pow]
  have hsqrt : 0 < Real.sqrt D := Real.sqrt_pos.2 (by exact_mod_cast hD)
  have hscale : 0 < chartScale u := chartScale_pos u
  rw [show chartGradient sign (chartRotatedForm hsign u z) u =
      fun a ↦ (chartScale u * Real.sqrt D * sign ^ (D - 1)) *
        z (poleLinearIndex d D hD a) by
    funext a
    exact chartGradient_chartRotatedForm hD hsign u z a]
  rw [euclideanNorm_const_mul]
  rw [abs_mul, abs_mul, abs_of_pos hscale, abs_of_pos hsqrt, habsPow]
  ring

theorem uniform_gradient_scale_lt
    {d D : ℕ} (hD : 2 ≤ D) {sign : ℝ} (hsign : sign ^ 2 = 1)
    {u : Fin d → ℝ} (hu : Kostlan.euclideanNorm u < 2)
    (z : StandardCoeff (d + 1) D) {eta : ℝ}
    (hgrad : Kostlan.euclideanNorm
      (chartGradient sign (chartRotatedForm hsign u z) u) < eta) :
    Kostlan.euclideanNorm
        (fun a ↦ (2 / 5 : ℝ) * z (poleLinearIndex d D (by omega) a)) < eta := by
  rw [chartGradient_norm_chartRotatedForm (by omega) hsign] at hgrad
  rw [euclideanNorm_const_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5)]
  have hsqrt : 1 ≤ Real.sqrt D := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ D by omega))
  have hscale := two_fifths_lt_chartScale_of_euclideanNorm_lt_two hu
  have hnorm : 0 ≤ Kostlan.euclideanNorm
      (fun a ↦ z (poleLinearIndex d D (by omega) a)) := by
    unfold Kostlan.euclideanNorm
    positivity
  have hcoeff : (2 / 5 : ℝ) ≤ chartScale u * Real.sqrt D := by
    calc
      (2 / 5 : ℝ) ≤ chartScale u := le_of_lt hscale
      _ = chartScale u * 1 := by ring
      _ ≤ chartScale u * Real.sqrt D :=
        mul_le_mul_of_nonneg_left hsqrt (le_of_lt (chartScale_pos u))
  calc
    (2 / 5 : ℝ) * Kostlan.euclideanNorm
        (fun a ↦ z (poleLinearIndex d D (by omega) a)) ≤
      chartScale u * Real.sqrt D * Kostlan.euclideanNorm
        (fun a ↦ z (poleLinearIndex d D (by omega) a)) :=
      mul_le_mul_of_nonneg_right hcoeff hnorm
    _ < eta := hgrad

theorem chart_scalar_shift_lower
    {d D : ℕ} (hD : 2 ≤ D) {u : Fin d → ℝ}
    (hu : Kostlan.euclideanNorm u < 2) :
    8 / 25 ≤ (D : ℝ) * chartScale u ^ 2 := by
  have hs := two_fifths_lt_chartScale_of_euclideanNorm_lt_two hu
  have hDc : (2 : ℝ) ≤ D := by exact_mod_cast hD
  nlinarith [sq_nonneg (chartScale u - 2 / 5)]

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
