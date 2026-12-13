import OptimalConvergenceRates.AverageCase.UpperBounds.RegularZeroDetectorC1

/-!
# Pointwise `C¹` regular-zero detector theorem

The global detector contracts are convenient assumptions for assembly, but concrete chart
arguments produce one regular zero at a time.  This module exposes that direct interface: a
single `C¹` witness with nonzero derivative determinant yields the uniform positive detector
liminf, with no global hypothesis over arbitrary maps.
-/

open Filter MeasureTheory Set
open scoped Pointwise Topology

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan

/-- The local data carried by one regular zero of a concrete chart-gradient map. -/
structure RegularZeroC1Witness {d : ℕ}
    (Z : (Fin d → ℝ) → (Fin d → ℝ))
    (jacobian minStretch : (Fin d → ℝ) → ℝ) (eps : ℝ) where
  center : Fin d → ℝ
  derivative : (Fin d → ℝ) →L[ℝ] Fin d → ℝ
  center_inner : euclideanNorm center ≤ 1
  isRoot : Z center = 0
  det_ne_zero : LinearMap.det derivative.toLinearMap ≠ 0
  jacobian_center : jacobian center = |LinearMap.det derivative.toLinearMap|
  small_stretch : minStretch center ≤ 4 * eps
  jacobian_continuousAt : ContinuousAt jacobian center
  minStretch_continuousAt : ContinuousAt minStretch center
  hasFDerivAt : HasFDerivAt Z derivative center

/-- A concrete regular `C¹` zero forces the dimension-only positive lower liminf used in the
one-sided detector argument. -/
theorem regularZeroDetector_liminf_lower_of_c1Witness {d : ℕ} (hd : 0 < d)
    (Z : (Fin d → ℝ) → (Fin d → ℝ))
    (jacobian minStretch : (Fin d → ℝ) → ℝ) {eps : ℝ} (heps : 0 < eps)
    (w : RegularZeroC1Witness Z jacobian minStretch eps) :
    ENNReal.ofReal (detectorReferenceConstant d) ≤
      Filter.liminf (fun j : ℕ ↦
        regularZeroDetector Z jacobian minStretch (detectorScale j) eps) Filter.atTop := by
  let e : (Fin d → ℝ) ≃ₗ[ℝ] Fin d → ℝ :=
    w.derivative.toLinearMap.equivOfDetNeZero w.det_ne_zero
  let L : (Fin d → ℝ) →ₗ[ℝ] Fin d → ℝ := e.symm
  let delta : ℝ := |LinearMap.det w.derivative.toLinearMap|
  have hdelta : 0 < delta := abs_pos.mpr w.det_ne_zero
  have hdetL : |LinearMap.det L| = delta⁻¹ := by
    rw [show LinearMap.det L =
        (LinearMap.det w.derivative.toLinearMap)⁻¹ by
      exact LinearEquiv.det_coe_symm e]
    simp [delta, abs_inv]
  have hright : ∀ v, w.derivative (L v) = v := by
    intro v
    exact e.apply_symm_apply v
  have hremainders := eventually_uniform_detector_remainder_of_hasFDerivAt
    hd Z w.center w.derivative L w.hasFDerivAt
  have hmark : ∀ᶠ j : ℕ in atTop,
      ∀ u ∈ detectorAffineSet w.center (detectorScale j) L (detectorReferenceCube d),
        euclideanNorm (Z u) < detectorScale j := by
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
    rw [w.isRoot, sub_zero, w.derivative.map_smul, hright] at hremj
    calc
      euclideanNorm (Z (w.center + detectorScale j • L v)) =
          euclideanNorm
            (detectorScale j • v +
              (Z (w.center + detectorScale j • L v) - detectorScale j • v)) := by
        congr 2
        abel
      _ ≤ euclideanNorm (detectorScale j • v) +
            euclideanNorm
              (Z (w.center + detectorScale j • L v) - detectorScale j • v) :=
        euclideanNorm_add_le _ _
      _ < detectorScale j / 4 + (3 / 4 : ℝ) * detectorScale j :=
        add_lt_add hlinear hremj
      _ = detectorScale j := by ring
  have houterCenter : euclideanNorm w.center < 2 :=
    lt_of_le_of_lt w.center_inner (by norm_num)
  have houterNhd : {u : Fin d → ℝ | euclideanNorm u < 2} ∈ 𝓝 w.center :=
    continuous_euclideanNorm.continuousAt.eventually_lt continuousAt_const houterCenter
  have hstretchCenter : minStretch w.center < 8 * eps := by
    linarith [w.small_stretch]
  have hstretchNhd : {u : Fin d → ℝ | minStretch u < 8 * eps} ∈ 𝓝 w.center :=
    w.minStretch_continuousAt.eventually_lt continuousAt_const hstretchCenter
  have hjacCenter : delta / 2 < jacobian w.center := by
    rw [w.jacobian_center]
    exact half_lt_self hdelta
  have hjacNhd : {u : Fin d → ℝ | delta / 2 < jacobian u} ∈ 𝓝 w.center :=
    continuousAt_const.eventually_lt w.jacobian_continuousAt hjacCenter
  have houter := eventually_detectorReferenceAffineSet_subset hd w.center L houterNhd
  have hstretch := eventually_detectorReferenceAffineSet_subset hd w.center L hstretchNhd
  have hjac := eventually_detectorReferenceAffineSet_subset hd w.center L hjacNhd
  rw [ofReal_detectorReferenceConstant]
  apply le_liminf_of_le (by isBoundedDefault)
  filter_upwards [hmark, houter, hstretch, hjac] with j hZ hout hmin hj
  have hdetpos : 0 < |LinearMap.det L| := by rw [hdetL]; positivity
  have hdetne : LinearMap.det L ≠ 0 := abs_pos.mp hdetpos
  have hmeas := measurableSet_detectorAffineSet w.center (detectorScale_pos j).ne'
    L hdetne (measurableSet_detectorReferenceCube d)
  apply regularZeroDetector_lower_bound_of_affineSet
    Z jacobian minStretch w.center (detectorScale_pos j) hdelta L
      (detectorReferenceCube d) hdetL hmeas hout
  · intro u hu
    exact ⟨hZ u hu, hmin hu⟩
  · intro u hu
    exact (hj hu).le

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
