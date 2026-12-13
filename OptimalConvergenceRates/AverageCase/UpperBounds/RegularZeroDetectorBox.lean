import OptimalConvergenceRates.AverageCase.UpperBounds.RegularZeroDetector

/-!
# Measurable-box lower bound for the regular-zero detector

This is the measure-theoretic core of the affine-box argument.  Once a measurable set lies in
the marked detector region and the Jacobian is bounded below there, its volume gives a direct
lower bound for the detector.
-/

open MeasureTheory Set

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

/-- A measurable subset of the marked region gives a quantitative detector lower bound. -/
theorem regularZeroDetector_lower_bound_of_set {d : ℕ}
    (Z : (Fin d → ℝ) → (Fin d → ℝ))
    (jacobian minStretch : (Fin d → ℝ) → ℝ)
    (eta eps jacLower : ℝ) (T : Set (Fin d → ℝ))
    (hTmeas : MeasurableSet T)
    (hTouter : T ⊆ {u | Kostlan.euclideanNorm u < 2})
    (hmark : ∀ u ∈ T,
      Kostlan.euclideanNorm (Z u) < eta ∧ minStretch u < 8 * eps)
    (hjac : ∀ u ∈ T, jacLower ≤ jacobian u) :
    ENNReal.ofReal (eta⁻¹ ^ d) *
        (ENNReal.ofReal jacLower * volume T) ≤
      regularZeroDetector Z jacobian minStretch eta eps := by
  unfold regularZeroDetector
  gcongr
  calc
    ENNReal.ofReal jacLower * volume T =
        ∫⁻ _u : Fin d → ℝ in T, ENNReal.ofReal jacLower := by
      rw [setLIntegral_const]
    _ ≤ ∫⁻ u : Fin d → ℝ in T,
        if Kostlan.euclideanNorm (Z u) < eta ∧ minStretch u < 8 * eps then
          ENNReal.ofReal (jacobian u)
        else 0 := by
      apply setLIntegral_mono' hTmeas
      intro u hu
      simp only [hmark u hu]
      exact ENNReal.ofReal_le_ofReal (hjac u hu)
    _ ≤ ∫⁻ u : Fin d → ℝ in {u | Kostlan.euclideanNorm u < 2},
        if Kostlan.euclideanNorm (Z u) < eta ∧ minStretch u < 8 * eps then
          ENNReal.ofReal (jacobian u)
        else 0 := lintegral_mono_set hTouter

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
