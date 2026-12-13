import OptimalConvergenceRates.AverageCase.UpperBounds.RegularZeroDetectorAffine

/-!
# Measurability of detector affine sets

A nonzero scalar dilation and an invertible linear map are measurable equivalences. Therefore
they preserve measurability of the reference set, as does the final translation.
-/

open MeasureTheory Set
open scoped Pointwise

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

/-- A nondegenerate affine image of a measurable set is measurable. -/
theorem measurableSet_detectorAffineSet {d : ℕ} (u₀ : Fin d → ℝ) {eta : ℝ}
    (heta : eta ≠ 0) (L : (Fin d → ℝ) →ₗ[ℝ] Fin d → ℝ)
    (hdet : LinearMap.det L ≠ 0) {C : Set (Fin d → ℝ)} (hC : MeasurableSet C) :
    MeasurableSet (detectorAffineSet u₀ eta L C) := by
  let e := (L.equivOfDetNeZero hdet).toContinuousLinearEquiv
  have hL : MeasurableSet (L '' C) := by
    have he := e.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr hC
    simpa [e] using he
  have hscale : MeasurableSet (eta • (L '' C)) := by
    rw [← Set.image_smul]
    exact (MeasurableEquiv.smul₀ eta heta).measurableSet_image.mpr hL
  unfold detectorAffineSet
  rw [Set.singleton_add]
  exact (MeasurableEquiv.addLeft u₀).measurableSet_image.mpr hscale

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
