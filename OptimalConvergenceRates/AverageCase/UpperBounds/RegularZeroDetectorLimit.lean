import OptimalConvergenceRates.AverageCase.UpperBounds.RegularZeroDetectorAffineMeasurable

/-!
# From eventual affine boxes to the regular-zero detector

The remaining calculus input at a regular zero is expressed as eventual containment and
continuity properties for the explicit shrinking affine cubes. This module proves that those
pointwise eventual properties imply the detector's uniform positive liminf.
-/

open MeasureTheory Set Filter

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

/-- The reciprocal integer scale used in the detector limit. -/
def detectorScale (j : ℕ) : ℝ := ((j : ℝ) + 1)⁻¹

theorem detectorScale_pos (j : ℕ) : 0 < detectorScale j := by
  unfold detectorScale
  positivity

/-- The precise local calculus input still needed at a regular zero. It asserts that the
shrinking inverse-derivative images of the fixed reference cube eventually stay in the chart,
are detector-marked, and retain half the central absolute Jacobian. -/
def HasEventualDetectorAffineBoxes (d : ℕ) : Prop :=
  ∀ (Z : (Fin d → ℝ) → (Fin d → ℝ))
    (jacobian minStretch : (Fin d → ℝ) → ℝ) (eps : ℝ),
    0 < eps →
    (∃ u, Kostlan.euclideanNorm u ≤ 1 ∧ Z u = 0 ∧
      0 < jacobian u ∧ minStretch u ≤ 4 * eps) →
    ∃ (u₀ : Fin d → ℝ) (delta : ℝ)
      (L : (Fin d → ℝ) →ₗ[ℝ] Fin d → ℝ),
      0 < delta ∧ |LinearMap.det L| = delta⁻¹ ∧
      ∀ᶠ j : ℕ in Filter.atTop,
        detectorAffineSet u₀ (detectorScale j) L (detectorReferenceCube d) ⊆
          {u | Kostlan.euclideanNorm u < 2} ∧
        (∀ u ∈ detectorAffineSet u₀ (detectorScale j) L (detectorReferenceCube d),
          Kostlan.euclideanNorm (Z u) < detectorScale j ∧
            minStretch u < 8 * eps) ∧
        ∀ u ∈ detectorAffineSet u₀ (detectorScale j) L (detectorReferenceCube d),
          delta / 2 ≤ jacobian u

/-- Eventual affine-box control proves the uniform regular-zero detector contract. -/
theorem hasRegularZeroDetector_of_eventualAffineBoxes {d : ℕ} (hd : 0 < d)
    (hboxes : HasEventualDetectorAffineBoxes d) : HasRegularZeroDetector d := by
  refine ⟨detectorReferenceConstant d, detectorReferenceConstant_pos hd, ?_⟩
  intro Z jacobian minStretch eps heps hzero
  obtain ⟨u₀, delta, L, hdelta, hdet, heventual⟩ :=
    hboxes Z jacobian minStretch eps heps hzero
  have hdetpos : 0 < |LinearMap.det L| := by
    rw [hdet]
    positivity
  have hdetne : LinearMap.det L ≠ 0 := (abs_pos.mp hdetpos)
  rw [ofReal_detectorReferenceConstant]
  apply le_liminf_of_le (by isBoundedDefault)
  filter_upwards [heventual] with j hj
  have hmeas := measurableSet_detectorAffineSet u₀ (detectorScale_pos j).ne'
    L hdetne (measurableSet_detectorReferenceCube d)
  exact regularZeroDetector_lower_bound_of_affineSet
    Z jacobian minStretch u₀ (detectorScale_pos j) hdelta L (detectorReferenceCube d)
    hdet hmeas hj.1 hj.2.1 hj.2.2

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
