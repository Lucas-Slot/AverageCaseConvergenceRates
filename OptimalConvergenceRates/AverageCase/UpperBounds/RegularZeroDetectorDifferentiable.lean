import OptimalConvergenceRates.AverageCase.Kostlan.JetScaling
import OptimalConvergenceRates.AverageCase.UpperBounds.RegularZeroDetectorContinuity
import OptimalConvergenceRates.AverageCase.UpperBounds.ScalarShiftSpectral

/-!
# First-order remainder input for the regular-zero detector

This replaces the detector's last opaque marking condition by the calculation used in the
paper.  On the inverse-derivative image of the reference cube, the derivative contributes
`eta * v`, whose Euclidean norm is less than `eta / 4`; a uniform first-order remainder of
less than `3 * eta / 4` then marks the entire affine box.
-/

open Finset Filter Set
open scoped BigOperators Pointwise Topology

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan

/-- The Euclidean norm of a `d`-tuple is at most `d` times its supremum norm.  This deliberately
loose equivalence constant is sufficient because the reference cube has radius `1 / (4d)`. -/
theorem euclideanNorm_le_card_mul_norm {d : ℕ} (hd : 0 < d) (x : Fin d → ℝ) :
    euclideanNorm x ≤ (d : ℝ) * ‖x‖ := by
  unfold euclideanNorm
  have hdreal : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsum : ∑ i, x i ^ 2 ≤ (d : ℝ) * ‖x‖ ^ 2 := by
    calc
      ∑ i, x i ^ 2 ≤ ∑ _i : Fin d, ‖x‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have habs : |x i| ≤ ‖x‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
        rw [← sq_abs (x i)]
        exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr habs
      _ = (d : ℝ) * ‖x‖ ^ 2 := by simp
  calc
    √(∑ i, x i ^ 2) ≤ √((d : ℝ) * ‖x‖ ^ 2) := Real.sqrt_le_sqrt hsum
    _ ≤ (d : ℝ) * ‖x‖ := by
      rw [Real.sqrt_le_iff]
      constructor
      · positivity
      · nlinarith [sq_nonneg ‖x‖,
          mul_nonneg (by positivity : (0 : ℝ) ≤ d) (sq_nonneg ‖x‖)]

/-- The particular radius of the reference cube leaves three quarters of the scale for the
first-order remainder. -/
theorem euclideanNorm_lt_quarter_of_mem_detectorReferenceCube {d : ℕ} (hd : 0 < d)
    {v : Fin d → ℝ} (hv : v ∈ detectorReferenceCube d) :
    euclideanNorm v < 1 / 4 := by
  have hdreal : (0 : ℝ) < d := by exact_mod_cast hd
  have hradius : 0 < (4 * (d : ℝ))⁻¹ := by positivity
  have hnorm : ‖v‖ < (4 * (d : ℝ))⁻¹ := by
    rw [pi_norm_lt_iff hradius]
    intro i
    rw [Real.norm_eq_abs]
    have hi := hv i (Set.mem_univ i)
    exact abs_lt.mpr hi
  calc
    euclideanNorm v ≤ (d : ℝ) * ‖v‖ := euclideanNorm_le_card_mul_norm hd v
    _ < (d : ℝ) * (4 * (d : ℝ))⁻¹ := mul_lt_mul_of_pos_left hnorm hdreal
    _ = 1 / 4 := by field_simp

theorem euclideanNorm_add_le {d : ℕ} (x y : Fin d → ℝ) :
    euclideanNorm (x + y) ≤ euclideanNorm x + euclideanNorm y := by
  rw [← norm_toLp_eq_euclideanNorm, ← norm_toLp_eq_euclideanNorm,
    ← norm_toLp_eq_euclideanNorm]
  exact norm_add_le _ _

/-- Explicit inverse-derivative data for the detector proof.  The remainder condition is the
uniform-on-the-fixed-cube consequence of differentiability at the regular zero. -/
def HasUniformDetectorFirstOrderRemainder (d : ℕ) : Prop :=
  ∀ (Z : (Fin d → ℝ) → (Fin d → ℝ))
    (jacobian minStretch : (Fin d → ℝ) → ℝ) (eps : ℝ),
    0 < eps →
    (∃ u, euclideanNorm u ≤ 1 ∧ Z u = 0 ∧
      0 < jacobian u ∧ minStretch u ≤ 4 * eps) →
    ∃ (u₀ : Fin d → ℝ) (delta : ℝ)
      (B L : (Fin d → ℝ) →ₗ[ℝ] Fin d → ℝ),
      euclideanNorm u₀ ≤ 1 ∧ Z u₀ = 0 ∧
      jacobian u₀ = delta ∧ 0 < delta ∧
      |LinearMap.det L| = delta⁻¹ ∧
      minStretch u₀ ≤ 4 * eps ∧
      ContinuousAt jacobian u₀ ∧ ContinuousAt minStretch u₀ ∧
      (∀ v, B (L v) = v) ∧
      ∀ᶠ j : ℕ in atTop,
        ∀ v ∈ detectorReferenceCube d,
          euclideanNorm
              (Z (u₀ + detectorScale j • L v) - Z u₀ -
                B (detectorScale j • L v)) <
            (3 / 4 : ℝ) * detectorScale j

/-- The inverse-derivative identity and the `3/4` remainder estimate imply the detector's
scaled small-value mark. -/
theorem hasEventualDetectorLinearization_of_firstOrderRemainder {d : ℕ} (hd : 0 < d)
    (hrem : HasUniformDetectorFirstOrderRemainder d) :
    HasEventualDetectorLinearization d := by
  intro Z jacobian minStretch eps heps hzero
  obtain ⟨u₀, delta, B, L, hu₀, hroot, hjac0, hdelta, hdet,
    hstretch0, hjacContinuous, hstretchContinuous, hremainders⟩ :=
    hrem Z jacobian minStretch eps heps hzero
  refine ⟨u₀, delta, L, hu₀, hroot, hjac0, hdelta, hdet, hstretch0,
    hjacContinuous, hstretchContinuous, ?_⟩
  rcases hremainders with ⟨hright, hremainders⟩
  filter_upwards [hremainders] with j hj u hu
  rw [mem_detectorAffineSet_iff] at hu
  obtain ⟨v, hv, rfl⟩ := hu
  have hscale : 0 < detectorScale j := detectorScale_pos j
  have hvsmall : euclideanNorm v < 1 / 4 :=
    euclideanNorm_lt_quarter_of_mem_detectorReferenceCube hd hv
  have hlinear :
      euclideanNorm (detectorScale j • v) < detectorScale j / 4 := by
    rw [show detectorScale j • v = fun i ↦ detectorScale j * v i by rfl,
      euclideanNorm_const_mul, abs_of_pos hscale]
    nlinarith
  have hremj := hj v hv
  rw [hroot, sub_zero, B.map_smul, hright] at hremj
  calc
    euclideanNorm (Z (u₀ + detectorScale j • L v)) =
        euclideanNorm
          (detectorScale j • v +
            (Z (u₀ + detectorScale j • L v) - detectorScale j • v)) := by
      congr 2
      abel
    _ ≤ euclideanNorm (detectorScale j • v) +
          euclideanNorm
            (Z (u₀ + detectorScale j • L v) - detectorScale j • v) :=
      euclideanNorm_add_le _ _
    _ < detectorScale j / 4 + (3 / 4 : ℝ) * detectorScale j :=
      add_lt_add hlinear hremj
    _ = detectorScale j := by ring

theorem hasRegularZeroDetector_of_firstOrderRemainder {d : ℕ} (hd : 0 < d)
    (hrem : HasUniformDetectorFirstOrderRemainder d) : HasRegularZeroDetector d :=
  hasRegularZeroDetector_of_linearization hd
    (hasEventualDetectorLinearization_of_firstOrderRemainder hd hrem)

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
