import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import OptimalConvergenceRates.AverageCase.UpperBounds.CriticalHessian

/-!
# One-sided regular-zero detector

The detector and Fatou transfer used in place of a coarea formula.
-/

open MeasureTheory Set Filter

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

/-- A nonnegative detector integral. `jacobian` is the absolute Jacobian determinant and
`minStretch` is the least singular value; later modules instantiate both from a derivative. -/
def regularZeroDetector {d : ℕ} (Z : (Fin d → ℝ) → (Fin d → ℝ))
    (jacobian minStretch : (Fin d → ℝ) → ℝ) (η eps : ℝ) : ENNReal :=
  ENNReal.ofReal (η⁻¹ ^ d) *
    ∫⁻ u in {u | Kostlan.euclideanNorm u < 2},
      if Kostlan.euclideanNorm (Z u) < η ∧ minStretch u < 8 * eps then
        ENNReal.ofReal (jacobian u)
      else 0

/-- Contract proved by the affine-box argument: a regular zero in the inner chart forces a
dimension-only positive lower limit of the detector. -/
def HasRegularZeroDetector (d : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (Z : (Fin d → ℝ) → (Fin d → ℝ))
      (jacobian minStretch : (Fin d → ℝ) → ℝ) (eps : ℝ),
      0 < eps →
      (∃ u, Kostlan.euclideanNorm u ≤ 1 ∧ Z u = 0 ∧
        0 < jacobian u ∧ minStretch u ≤ 4 * eps) →
      ENNReal.ofReal c ≤
        Filter.liminf (fun j : ℕ ↦
          regularZeroDetector Z jacobian minStretch ((j : ℝ) + 1)⁻¹ eps) Filter.atTop


/-- Fatou transfer in the direction used by the detector: an almost-everywhere lower
liminf domination and uniform bounds on the approximating integrals bound the target
nonnegative integral. -/
theorem lintegral_le_of_ae_le_liminf_of_uniform_bound
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ENNReal} {F : ℕ → α → ENNReal} {B : ENNReal}
    (hF : ∀ j, Measurable (F j))
    (hpoint : f ≤ᵐ[μ] fun x ↦ liminf (fun j ↦ F j x) atTop)
    (hbound : ∀ j, ∫⁻ x, F j x ∂μ ≤ B) :
    ∫⁻ x, f x ∂μ ≤ B := by
  calc
    ∫⁻ x, f x ∂μ ≤ ∫⁻ x, liminf (fun j ↦ F j x) atTop ∂μ :=
      lintegral_mono_ae hpoint
    _ ≤ liminf (fun j ↦ ∫⁻ x, F j x ∂μ) atTop := lintegral_liminf_le hF
    _ ≤ B := liminf_le_of_frequently_le' (Frequently.of_forall hbound)


end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
