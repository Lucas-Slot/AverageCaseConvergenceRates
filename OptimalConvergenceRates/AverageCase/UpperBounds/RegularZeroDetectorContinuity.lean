import OptimalConvergenceRates.AverageCase.UpperBounds.CriticalHessianTopology
import OptimalConvergenceRates.AverageCase.UpperBounds.RegularZeroDetectorLimit

/-!
# Continuity reduction for the regular-zero detector

The affine detector-box contract previously bundled four eventual conclusions.  This file
proves three of them from elementary facts: the reciprocal scale tends to zero, the reference
cube is bounded, and the outer norm, Jacobian, and least-stretch functions are continuous at
the regular zero.  The only eventual hypothesis left in `HasEventualDetectorLinearization` is
the first-order estimate that marks the box by `‖Z u‖ < detectorScale j`.
-/

open MeasureTheory Set Filter Metric
open scoped Pointwise Topology

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

theorem detectorScale_tendsto_zero :
    Tendsto detectorScale atTop (𝓝 0) := by
  unfold detectorScale
  exact tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)

theorem mem_detectorAffineSet_iff {d : ℕ} (u₀ u : Fin d → ℝ) (eta : ℝ)
    (L : (Fin d → ℝ) →ₗ[ℝ] Fin d → ℝ) (C : Set (Fin d → ℝ)) :
    u ∈ detectorAffineSet u₀ eta L C ↔
      ∃ v ∈ C, u = u₀ + eta • L v := by
  simp only [detectorAffineSet, Set.mem_add, Set.mem_singleton_iff,
    Set.mem_smul_set]
  constructor
  · rintro ⟨a, rfl, _w, ⟨y, ⟨v, hv, rfl⟩, hy⟩, rfl⟩
    exact ⟨v, hv, by simp [← hy]⟩
  · rintro ⟨v, hv, rfl⟩
    refine ⟨u₀, rfl, eta • L v, ?_, rfl⟩
    exact ⟨L v, ⟨v, hv, rfl⟩, rfl⟩

/-- Affine images of a uniformly bounded set shrink into every neighborhood when their scalar
scale tends to zero. -/
theorem eventually_detectorAffineSet_subset
    {d : ℕ} {eta : ℕ → ℝ} (heta : Tendsto eta atTop (𝓝 0))
    (u₀ : Fin d → ℝ) (L : (Fin d → ℝ) →ₗ[ℝ] Fin d → ℝ)
    (C : Set (Fin d → ℝ)) (R : ℝ)
    (hbound : ∀ v ∈ C, ‖L v‖ ≤ R) {U : Set (Fin d → ℝ)}
    (hU : U ∈ 𝓝 u₀) :
    ∀ᶠ j : ℕ in atTop, detectorAffineSet u₀ (eta j) L C ⊆ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hprod : Tendsto (fun j ↦ ‖eta j‖ * R) atTop (𝓝 0) := by
    simpa using heta.norm.mul_const R
  have heventual : ∀ᶠ j : ℕ in atTop, ‖eta j‖ * R < ε :=
    hprod.eventually_lt tendsto_const_nhds (by simpa using hε)
  filter_upwards [heventual] with j hj u hu
  rw [mem_detectorAffineSet_iff] at hu
  obtain ⟨v, hv, rfl⟩ := hu
  apply hball
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
  exact (mul_le_mul_of_nonneg_left (hbound v hv) (norm_nonneg _)).trans_lt hj

/-- The coordinate radius `1 / (4d)` makes the reference cube lie in the unit ball for the
ambient supremum norm. -/
theorem norm_le_one_of_mem_detectorReferenceCube {d : ℕ} (hd : 0 < d)
    {v : Fin d → ℝ} (hv : v ∈ detectorReferenceCube d) : ‖v‖ ≤ 1 := by
  have hdreal : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hden : (1 : ℝ) ≤ 4 * d := by nlinarith
  have hinv : (4 * (d : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hden
  rw [pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  rw [Real.norm_eq_abs]
  have hi := hv i (Set.mem_univ i)
  exact (abs_le.mpr ⟨hi.1.le, hi.2.le⟩).trans hinv

theorem detectorReferenceCube_linear_image_bounded {d : ℕ} (hd : 0 < d)
    (L : (Fin d → ℝ) →ₗ[ℝ] Fin d → ℝ) :
    ∀ v ∈ detectorReferenceCube d, ‖L v‖ ≤ ‖L.toContinuousLinearMap‖ := by
  intro v hv
  calc
    ‖L v‖ ≤ ‖L.toContinuousLinearMap‖ * ‖v‖ :=
      L.toContinuousLinearMap.le_opNorm v
    _ ≤ ‖L.toContinuousLinearMap‖ * 1 := by
      gcongr
      exact norm_le_one_of_mem_detectorReferenceCube hd hv
    _ = ‖L.toContinuousLinearMap‖ := mul_one _

/-- The concrete detector boxes converge uniformly to their center. -/
theorem eventually_detectorReferenceAffineSet_subset {d : ℕ} (hd : 0 < d)
    (u₀ : Fin d → ℝ) (L : (Fin d → ℝ) →ₗ[ℝ] Fin d → ℝ)
    {U : Set (Fin d → ℝ)} (hU : U ∈ 𝓝 u₀) :
    ∀ᶠ j : ℕ in atTop,
      detectorAffineSet u₀ (detectorScale j) L (detectorReferenceCube d) ⊆ U :=
  eventually_detectorAffineSet_subset detectorScale_tendsto_zero u₀ L
    (detectorReferenceCube d) ‖L.toContinuousLinearMap‖
    (detectorReferenceCube_linear_image_bounded hd L) hU

/-- Reduced local input for the detector.  The surviving eventual estimate is precisely the
first-order linearization statement for `Z`; containment in the chart and the Jacobian and
least-stretch bounds are recovered from continuity. -/
def HasEventualDetectorLinearization (d : ℕ) : Prop :=
  ∀ (Z : (Fin d → ℝ) → (Fin d → ℝ))
    (jacobian minStretch : (Fin d → ℝ) → ℝ) (eps : ℝ),
    0 < eps →
    (∃ u, Kostlan.euclideanNorm u ≤ 1 ∧ Z u = 0 ∧
      0 < jacobian u ∧ minStretch u ≤ 4 * eps) →
    ∃ (u₀ : Fin d → ℝ) (delta : ℝ)
      (L : (Fin d → ℝ) →ₗ[ℝ] Fin d → ℝ),
      Kostlan.euclideanNorm u₀ ≤ 1 ∧ Z u₀ = 0 ∧
      jacobian u₀ = delta ∧ 0 < delta ∧
      |LinearMap.det L| = delta⁻¹ ∧
      minStretch u₀ ≤ 4 * eps ∧
      ContinuousAt jacobian u₀ ∧ ContinuousAt minStretch u₀ ∧
      ∀ᶠ j : ℕ in atTop,
        ∀ u ∈ detectorAffineSet u₀ (detectorScale j) L (detectorReferenceCube d),
          Kostlan.euclideanNorm (Z u) < detectorScale j

/-- Continuity upgrades the reduced first-order linearization input to the complete eventual
affine-box contract. -/
theorem hasEventualDetectorAffineBoxes_of_linearization {d : ℕ} (hd : 0 < d)
    (hlinear : HasEventualDetectorLinearization d) :
    HasEventualDetectorAffineBoxes d := by
  intro Z jacobian minStretch eps heps hzero
  obtain ⟨u₀, delta, L, hu₀, _hroot, hjac0, hdelta, hdet,
    hstretch0, hjacContinuous, hstretchContinuous, hlinearize⟩ :=
    hlinear Z jacobian minStretch eps heps hzero
  refine ⟨u₀, delta, L, hdelta, hdet, ?_⟩
  have houterCenter : Kostlan.euclideanNorm u₀ < 2 := lt_of_le_of_lt hu₀ (by norm_num)
  have houterNhd : {u : Fin d → ℝ | Kostlan.euclideanNorm u < 2} ∈ 𝓝 u₀ :=
    continuous_euclideanNorm.continuousAt.eventually_lt continuousAt_const houterCenter
  have hstretchCenter : minStretch u₀ < 8 * eps := by linarith
  have hstretchNhd : {u : Fin d → ℝ | minStretch u < 8 * eps} ∈ 𝓝 u₀ :=
    hstretchContinuous.eventually_lt continuousAt_const hstretchCenter
  have hjacCenter : delta / 2 < jacobian u₀ := by rw [hjac0]; linarith
  have hjacNhd : {u : Fin d → ℝ | delta / 2 < jacobian u} ∈ 𝓝 u₀ :=
    continuousAt_const.eventually_lt hjacContinuous hjacCenter
  have houter := eventually_detectorReferenceAffineSet_subset hd u₀ L houterNhd
  have hstretch := eventually_detectorReferenceAffineSet_subset hd u₀ L hstretchNhd
  have hjac := eventually_detectorReferenceAffineSet_subset hd u₀ L hjacNhd
  filter_upwards [hlinearize, houter, hstretch, hjac] with j hZ hout hmin hj
  refine ⟨hout, ?_, ?_⟩
  · intro u hu
    exact ⟨hZ u hu, hmin hu⟩
  · intro u hu
    exact (hj hu).le

theorem hasRegularZeroDetector_of_linearization {d : ℕ} (hd : 0 < d)
    (hlinear : HasEventualDetectorLinearization d) : HasRegularZeroDetector d :=
  hasRegularZeroDetector_of_eventualAffineBoxes hd
    (hasEventualDetectorAffineBoxes_of_linearization hd hlinear)

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
