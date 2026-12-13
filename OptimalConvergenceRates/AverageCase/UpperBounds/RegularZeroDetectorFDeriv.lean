import OptimalConvergenceRates.AverageCase.UpperBounds.RegularZeroDetectorDifferentiable

/-!
# Fréchet differentiability supplies the detector remainder

The fixed reference cube is bounded, so the little-o remainder in a Fréchet derivative is
uniform along all scaled inverse-derivative directions.  This file proves that implication
and leaves the detector input in its natural form: a derivative, an inverse derivative, and
continuity of the two scalar spectral quantities.
-/

open Filter Set
open scoped Pointwise Topology

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan

/-- Fréchet differentiability at the center gives the uniform `3/4` remainder estimate on the
shrinking inverse-linear images of the reference cube. -/
theorem eventually_uniform_detector_remainder_of_hasFDerivAt {d : ℕ} (hd : 0 < d)
    (Z : (Fin d → ℝ) → (Fin d → ℝ)) (u₀ : Fin d → ℝ)
    (B : (Fin d → ℝ) →L[ℝ] Fin d → ℝ)
    (L : (Fin d → ℝ) →ₗ[ℝ] Fin d → ℝ)
    (hderiv : HasFDerivAt Z B u₀) :
    ∀ᶠ j : ℕ in atTop,
      ∀ v ∈ detectorReferenceCube d,
        euclideanNorm
            (Z (u₀ + detectorScale j • L v) - Z u₀ -
              B (detectorScale j • L v)) <
          (3 / 4 : ℝ) * detectorScale j := by
  let op : ℝ := ‖L.toContinuousLinearMap‖
  let c : ℝ := (8 * (d : ℝ) * (op + 1))⁻¹
  have hdreal : (0 : ℝ) < d := by exact_mod_cast hd
  have hop : 0 ≤ op := norm_nonneg _
  have hc : 0 < c := by
    dsimp [c]
    positivity
  have hlocal :
      {u : Fin d → ℝ |
        ‖Z u - Z u₀ - B (u - u₀)‖ ≤ c * ‖u - u₀‖} ∈ 𝓝 u₀ :=
    hderiv.isLittleO.bound hc
  have hboxes := eventually_detectorReferenceAffineSet_subset hd u₀ L hlocal
  filter_upwards [hboxes] with j hj v hv
  have hpoint :
      u₀ + detectorScale j • L v ∈
        detectorAffineSet u₀ (detectorScale j) L (detectorReferenceCube d) :=
    (mem_detectorAffineSet_iff _ _ _ _ _).2 ⟨v, hv, rfl⟩
  have hsup := hj hpoint
  have hsup' :
      ‖Z (u₀ + detectorScale j • L v) - Z u₀ -
          B (detectorScale j • L v)‖ ≤
        c * ‖detectorScale j • L v‖ := by
    change ‖Z (u₀ + detectorScale j • L v) - Z u₀ -
        B ((u₀ + detectorScale j • L v) - u₀)‖ ≤
      c * ‖(u₀ + detectorScale j • L v) - u₀‖ at hsup
    simpa only [add_sub_cancel_left] using hsup
  have hvnorm : ‖v‖ ≤ 1 := norm_le_one_of_mem_detectorReferenceCube hd hv
  have hLnorm : ‖L v‖ ≤ op := by
    calc
      ‖L v‖ ≤ ‖L.toContinuousLinearMap‖ * ‖v‖ :=
        L.toContinuousLinearMap.le_opNorm v
      _ ≤ ‖L.toContinuousLinearMap‖ * 1 := by gcongr
      _ = op := by simp [op]
  have hscale : 0 < detectorScale j := detectorScale_pos j
  have hdirection : ‖detectorScale j • L v‖ ≤ detectorScale j * op := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hscale]
    exact mul_le_mul_of_nonneg_left hLnorm hscale.le
  calc
    euclideanNorm
          (Z (u₀ + detectorScale j • L v) - Z u₀ -
            B (detectorScale j • L v)) ≤
        (d : ℝ) *
          ‖Z (u₀ + detectorScale j • L v) - Z u₀ -
            B (detectorScale j • L v)‖ :=
      euclideanNorm_le_card_mul_norm hd _
    _ ≤ (d : ℝ) * (c * ‖detectorScale j • L v‖) := by gcongr
    _ ≤ (d : ℝ) * (c * (detectorScale j * op)) := by gcongr
    _ ≤ (d : ℝ) * (c * (detectorScale j * (op + 1))) := by
      gcongr
      linarith
    _ = detectorScale j / 8 := by
      dsimp [c]
      field_simp
    _ < (3 / 4 : ℝ) * detectorScale j := by nlinarith

/-- Natural local differentiability input for the detector theorem. -/
def HasDifferentiableRegularZeroData (d : ℕ) : Prop :=
  ∀ (Z : (Fin d → ℝ) → (Fin d → ℝ))
    (jacobian minStretch : (Fin d → ℝ) → ℝ) (eps : ℝ),
    0 < eps →
    (∃ u, euclideanNorm u ≤ 1 ∧ Z u = 0 ∧
      0 < jacobian u ∧ minStretch u ≤ 4 * eps) →
    ∃ (u₀ : Fin d → ℝ) (delta : ℝ)
      (B : (Fin d → ℝ) →L[ℝ] Fin d → ℝ)
      (L : (Fin d → ℝ) →ₗ[ℝ] Fin d → ℝ),
      euclideanNorm u₀ ≤ 1 ∧ Z u₀ = 0 ∧
      jacobian u₀ = delta ∧ 0 < delta ∧
      |LinearMap.det L| = delta⁻¹ ∧
      minStretch u₀ ≤ 4 * eps ∧
      ContinuousAt jacobian u₀ ∧ ContinuousAt minStretch u₀ ∧
      HasFDerivAt Z B u₀ ∧
      ∀ v, B (L v) = v

theorem hasUniformDetectorFirstOrderRemainder_of_differentiableData {d : ℕ}
    (hd : 0 < d) (hdata : HasDifferentiableRegularZeroData d) :
    HasUniformDetectorFirstOrderRemainder d := by
  intro Z jacobian minStretch eps heps hzero
  obtain ⟨u₀, delta, B, L, hu₀, hroot, hjac0, hdelta, hdet,
    hstretch0, hjacContinuous, hstretchContinuous, hderiv, hright⟩ :=
    hdata Z jacobian minStretch eps heps hzero
  refine ⟨u₀, delta, B.toLinearMap, L, hu₀, hroot, hjac0, hdelta, hdet,
    hstretch0, hjacContinuous, hstretchContinuous, hright, ?_⟩
  exact eventually_uniform_detector_remainder_of_hasFDerivAt hd Z u₀ B L hderiv

theorem hasRegularZeroDetector_of_differentiableData {d : ℕ} (hd : 0 < d)
    (hdata : HasDifferentiableRegularZeroData d) : HasRegularZeroDetector d :=
  hasRegularZeroDetector_of_firstOrderRemainder hd
    (hasUniformDetectorFirstOrderRemainder_of_differentiableData hd hdata)

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
