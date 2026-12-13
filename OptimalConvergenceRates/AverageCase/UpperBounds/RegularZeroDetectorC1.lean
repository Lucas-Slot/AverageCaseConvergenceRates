import OptimalConvergenceRates.AverageCase.UpperBounds.RegularZeroDetectorFDeriv

/-!
# A direct `C¹` interface for the regular-zero detector

At a regular zero the derivative determinant is nonzero, hence the derivative has a canonical
linear inverse.  Its determinant is the reciprocal of the original determinant, exactly the
factor required by affine volume scaling.  This removes the inverse map and determinant
identity from the analytic input supplied by later chart-polynomial modules.
-/

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan

/-- Local `C¹` data in the form naturally supplied by a concrete chart-gradient map. -/
def HasC1RegularZeroData (d : ℕ) : Prop :=
  ∀ (Z : (Fin d → ℝ) → (Fin d → ℝ))
    (jacobian minStretch : (Fin d → ℝ) → ℝ) (eps : ℝ),
    0 < eps →
    (∃ u, euclideanNorm u ≤ 1 ∧ Z u = 0 ∧
      0 < jacobian u ∧ minStretch u ≤ 4 * eps) →
    ∃ (u₀ : Fin d → ℝ) (B : (Fin d → ℝ) →L[ℝ] Fin d → ℝ),
      euclideanNorm u₀ ≤ 1 ∧ Z u₀ = 0 ∧
      jacobian u₀ = |LinearMap.det B.toLinearMap| ∧
      LinearMap.det B.toLinearMap ≠ 0 ∧
      minStretch u₀ ≤ 4 * eps ∧
      ContinuousAt jacobian u₀ ∧ ContinuousAt minStretch u₀ ∧
      HasFDerivAt Z B u₀

/-- Nonzero derivative determinant canonically supplies all inverse-linear data required by
the differentiable detector interface. -/
theorem hasDifferentiableRegularZeroData_of_c1Data {d : ℕ}
    (hdata : HasC1RegularZeroData d) : HasDifferentiableRegularZeroData d := by
  intro Z jacobian minStretch eps heps hzero
  obtain ⟨u₀, B, hu₀, hroot, hjac, hdet, hstretch,
    hjacContinuous, hstretchContinuous, hderiv⟩ :=
    hdata Z jacobian minStretch eps heps hzero
  let e : (Fin d → ℝ) ≃ₗ[ℝ] Fin d → ℝ :=
    B.toLinearMap.equivOfDetNeZero hdet
  let L : (Fin d → ℝ) →ₗ[ℝ] Fin d → ℝ := e.symm
  let delta : ℝ := |LinearMap.det B.toLinearMap|
  have hdelta : 0 < delta := by
    exact abs_pos.mpr hdet
  have hdetL : |LinearMap.det L| = delta⁻¹ := by
    rw [show LinearMap.det L = (LinearMap.det B.toLinearMap)⁻¹ by
      exact LinearEquiv.det_coe_symm e]
    simp [delta, abs_inv]
  have hright : ∀ v, B (L v) = v := by
    intro v
    exact e.apply_symm_apply v
  exact ⟨u₀, delta, B, L, hu₀, hroot, hjac, hdelta, hdetL, hstretch,
    hjacContinuous, hstretchContinuous, hderiv, hright⟩

theorem hasRegularZeroDetector_of_c1Data {d : ℕ} (hd : 0 < d)
    (hdata : HasC1RegularZeroData d) : HasRegularZeroDetector d :=
  hasRegularZeroDetector_of_differentiableData hd
    (hasDifferentiableRegularZeroData_of_c1Data hdata)

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
