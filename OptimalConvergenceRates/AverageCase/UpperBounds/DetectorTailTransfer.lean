import OptimalConvergenceRates.AverageCase.UpperBounds.RegularZeroDetector
import OptimalConvergenceRates.AverageCase.UpperBounds.SmallHessianTail

/-!
# Fatou transfer from regular-zero detectors to weighted tails

This module isolates the measure-theoretic last step of the chart detector argument.  A
pointwise detector lower bound and a uniform quadratic estimate for its expectations imply
the quadratic weighted small-Hessian tail used by normalization.
-/

open MeasureTheory Filter

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

/-- Fatou's lemma with a constant reciprocal in front of the pointwise lower limit. -/
theorem lintegral_le_inv_mul_of_ae_le_inv_mul_liminf_of_uniform_bound
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ENNReal} {F : ℕ → α → ENNReal} {c B : ENNReal}
    (hF : ∀ j, Measurable (F j))
    (hpoint : f ≤ᵐ[μ] fun x ↦ c⁻¹ * liminf (fun j ↦ F j x) atTop)
    (hbound : ∀ j, ∫⁻ x, F j x ∂μ ≤ B) :
    ∫⁻ x, f x ∂μ ≤ c⁻¹ * B := by
  calc
    ∫⁻ x, f x ∂μ ≤ ∫⁻ x, c⁻¹ * liminf (fun j ↦ F j x) atTop ∂μ :=
      lintegral_mono_ae hpoint
    _ = c⁻¹ * ∫⁻ x, liminf (fun j ↦ F j x) atTop ∂μ := by
      rw [lintegral_const_mul _ (Measurable.liminf hF)]
    _ ≤ c⁻¹ * liminf (fun j ↦ ∫⁻ x, F j x ∂μ) atTop := by
      gcongr
      exact lintegral_liminf_le hF
    _ ≤ c⁻¹ * B := by
      gcongr
      exact liminf_le_of_frequently_le' (Frequently.of_forall hbound)

/-- A measurable family of detectors whose pointwise lower limit sees the weighted
small-Hessian event and whose expected values are uniformly `O(eps²)` supplies exactly the
nonnegative tail contract consumed by the normalization argument. -/
theorem hasLIntegralWeightedSmallHessianTail_of_detectorFatou
    {n D q : ℕ} {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (F : ℝ → ℕ → Kostlan.Form n D → ENNReal)
    (hF : ∀ eps j, Measurable (F eps j))
    (hpoint : ∀ eps, 0 < eps →
      (fun G : Kostlan.Form n D ↦
          ENNReal.ofReal (weightedSmallHessianIntegrand n D q eps G)) ≤ᵐ[Kostlan.law n D]
        fun G ↦ (ENNReal.ofReal c)⁻¹ * liminf (fun j ↦ F eps j G) atTop)
    (hbound : ∀ eps, 0 < eps → ∀ j,
      ∫⁻ G, F eps j G ∂(Kostlan.law n D) ≤ ENNReal.ofReal (C * eps ^ 2)) :
    HasLIntegralWeightedSmallHessianTail n D q := by
  refine ⟨C / c, div_pos hC hc, ?_⟩
  intro eps heps
  calc
    ∫⁻ G : Kostlan.Form n D,
        ENNReal.ofReal (weightedSmallHessianIntegrand n D q eps G) ∂(Kostlan.law n D)
        ≤ (ENNReal.ofReal c)⁻¹ * ENNReal.ofReal (C * eps ^ 2) :=
      lintegral_le_inv_mul_of_ae_le_inv_mul_liminf_of_uniform_bound
        (hF eps) (hpoint eps heps) (hbound eps heps)
    _ = ENNReal.ofReal ((C / c) * eps ^ 2) := by
      rw [← ENNReal.ofReal_inv_of_pos hc]
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]
      congr 1
      field_simp

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
