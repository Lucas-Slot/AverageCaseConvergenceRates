import OptimalConvergenceRates.AverageCase.UpperBounds.PlaneRotationDifferential

/-!
# Exact kernel commutation for arbitrary plane rotations

The normalized zonal kernel is covariant under every rotation written as two axial
reflections. Differentiating that finite covariance along an arbitrary orthonormal plane gives
commutation with the corresponding infinitesimal generator, without differentiating the
kernel and without introducing a factor depending on its degree.
-/

open Finset MvPolynomial Set Filter MeasureTheory
open scoped BigOperators Topology

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan QuarticConvergence SphereBallTransfers

/-- The arbitrary-plane vector field as a linear map. -/
def sphereRotationPlaneLinearMap {n : ℕ} (plane : SphereRotationPlane n) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun := sphereRotationPlaneVector plane
  map_add' := by
    intro x y
    funext i
    change sphereRotationPlaneVector plane (fun j ↦ x j + y j) i = _
    simp only [sphereRotationPlaneVector, dot_add_right, Pi.add_apply]
    ring
  map_smul' := by
    intro c x
    funext i
    change sphereRotationPlaneVector plane (fun j ↦ c * x j) i = _
    simp only [sphereRotationPlaneVector, Kostlan.dot_const_mul, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply]
    ring

/-- The arbitrary-plane vector field as a continuous linear map. -/
noncomputable def sphereRotationPlaneCLM {n : ℕ} (plane : SphereRotationPlane n) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  (sphereRotationPlaneLinearMap plane).toContinuousLinearMap

@[simp] theorem sphereRotationPlaneCLM_apply {n : ℕ}
    (plane : SphereRotationPlane n) (x : Fin n → ℝ) :
    sphereRotationPlaneCLM plane x = sphereRotationPlaneVector plane x := rfl

/-- First derivative along an arbitrary oriented sphere-plane rotation. -/
def spherePlaneRotationValue {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (plane : SphereRotationPlane n) (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ f x (sphereRotationPlaneVector plane x)

/-- One arbitrary-plane rotation derivative consumes one order of differentiability. -/
theorem contDiff_spherePlaneRotationValue_nat {n q : ℕ}
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ (q + 1) f)
    (plane : SphereRotationPlane n) :
    ContDiff ℝ q (spherePlaneRotationValue f plane) := by
  unfold spherePlaneRotationValue
  have hv : ContDiff ℝ q (fun y ↦ sphereRotationPlaneVector plane y) := by
    simpa only [← sphereRotationPlaneCLM_apply] using!
      (sphereRotationPlaneCLM plane).contDiff
  exact (hf.fderiv_right (m := q) (by exact_mod_cast Nat.lt_succ_self q)).clm_apply hv

/-- At a fixed angle, an arbitrary-plane rotation is continuous in its sphere argument. -/
theorem continuous_sphereRotationPlaneFlow_right {n : ℕ}
    (plane : SphereRotationPlane n) (t : ℝ) :
    Continuous (sphereRotationPlaneFlow plane t) := by
  rw [continuous_induced_rng]
  change Continuous (fun x ↦ (sphereRotationPlaneFlow plane t x).1)
  convert (sphereForwardRotationCLM
      (sphereRotationHalfAngleAxis plane t) plane.axis).continuous.comp
        continuous_subtype_val using 1
  funext x
  exact sphereTwoReflectionRotation_coe
    (sphereRotationHalfAngleAxis plane t) plane.axis x

/-- Chain rule along an arbitrary-plane rotation flow. -/
theorem hasDerivAt_comp_sphereRotationPlaneFlow {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    (plane : SphereRotationPlane n) (x : sphereSet n) (t : ℝ) :
    HasDerivAt (fun s ↦ f (sphereRotationPlaneFlow plane s x).1)
      (spherePlaneRotationValue f plane
        (sphereRotationPlaneFlow plane t x).1) t := by
  unfold spherePlaneRotationValue
  simpa only [Function.comp_apply] using!
    ((hf.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_sphereRotationPlaneFlow plane x t))

/-- Differentiation under one fixed normalized-kernel row along an arbitrary-plane rotation. -/
theorem hasDerivAt_integralSection_spherePlaneRotation {n : ℕ}
    (hn : 2 ≤ n) (p k : ℕ) (base x : sphereSet n)
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    (plane : SphereRotationPlane n) :
    HasDerivAt
      (fun t ↦ ∫ y : sphereSet n,
        normalizedZonalKernelSection p k base x y *
          f (sphereRotationPlaneFlow plane t y).1
        ∂normalizedSphereMeasure n)
      (∫ y : sphereSet n,
        normalizedZonalKernelSection p k base x y *
          spherePlaneRotationValue f plane y.1
        ∂normalizedSphereMeasure n) 0 := by
  letI : CompactSpace (sphereSet n) :=
    isCompact_iff_compactSpace.mp sphereSet_compact
  letI : IsProbabilityMeasure (normalizedSphereMeasure n) :=
    normalizedSphereMeasure_isProbability n (by omega)
  let row : sphereSet n → ℝ := fun y ↦
    normalizedZonalKernelSection p k base x y
  let v : sphereSet n → ℝ := fun y ↦ spherePlaneRotationValue f plane y.1
  have hrow : Continuous row :=
    continuous_normalizedZonalKernelSection_right p k base x
  have hv : Continuous v :=
    (contDiff_spherePlaneRotationValue_nat (q := 0) hf plane).continuous.comp
      continuous_subtype_val
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
  let F : ℝ → sphereSet n → ℝ := fun t y ↦
    row y * f (sphereRotationPlaneFlow plane t y).1
  let Fd : ℝ → sphereSet n → ℝ := fun t y ↦
    row y * v (sphereRotationPlaneFlow plane t y)
  let bound : sphereSet n → ℝ := fun y ↦ ‖row y‖ * M
  have hFcont (t : ℝ) : Continuous (F t) := by
    exact hrow.mul (hf.continuous.comp
      (continuous_subtype_val.comp
        (continuous_sphereRotationPlaneFlow_right plane t)))
  have hFdcont (t : ℝ) : Continuous (Fd t) := by
    exact hrow.mul (hv.comp (continuous_sphereRotationPlaneFlow_right plane t))
  have hboundcont : Continuous bound := hrow.norm.mul continuous_const
  have continuous_integrable {g : sphereSet n → ℝ} (hg : Continuous g) :
      Integrable g (normalizedSphereMeasure n) :=
    hg.integrable_of_hasCompactSupport
      ((isCompact_univ : IsCompact (Set.univ : Set (sphereSet n))).of_isClosed_subset
        (isClosed_tsupport g) (Set.subset_univ _))
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := normalizedSphereMeasure n) (F := F) (F' := Fd) (bound := bound)
    (s := Set.univ) (x₀ := (0 : ℝ)) univ_mem
    (Filter.Eventually.of_forall fun t ↦ (hFcont t).aestronglyMeasurable)
    (continuous_integrable (hFcont 0))
    ((hFdcont 0).aestronglyMeasurable)
    (by
      filter_upwards [] with y
      intro t _ht
      dsimp only [Fd, bound]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (hM (sphereRotationPlaneFlow plane t y) (Set.mem_univ _))
        (norm_nonneg _))
    (continuous_integrable hboundcont)
    (by
      filter_upwards [] with y
      intro t _ht
      dsimp only [F, Fd]
      exact (hasDerivAt_comp_sphereRotationPlaneFlow hf plane y t).const_mul
        (row y))
  simpa only [F, Fd, v, sphereRotationPlaneFlow_zero] using hdiff.2

/-- The normalized zonal operator commutes infinitesimally with every arbitrary-plane
rotation of a continuously differentiable source. -/
theorem hasDerivAt_normalizedFunctionZonalKernelValue_spherePlaneRotation {n : ℕ}
    (hn : 2 ≤ n) (p k : ℕ) (base : sphereSet n)
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    (plane : SphereRotationPlane n) (x : sphereSet n) :
    HasDerivAt
      (fun t ↦ normalizedFunctionZonalKernelValue p k base
        (fun y ↦ f y.1) (sphereRotationPlaneFlow plane t x).1)
      (normalizedFunctionZonalKernelValue p k base
        (fun y ↦ spherePlaneRotationValue f plane y.1) x.1) 0 := by
  have hint := hasDerivAt_integralSection_spherePlaneRotation
    hn p k base x hf plane
  rw [← normalizedFunctionZonalKernelValue_eq_integral_section
    p k base x (fun y ↦ spherePlaneRotationValue f plane y.1)] at hint
  apply hint.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun t ↦ by
    change normalizedFunctionZonalKernelValue p k base (fun y ↦ f y.1)
      (sphereRotationPlaneFlow plane t x).1 =
        ∫ y : sphereSet n, normalizedZonalKernelSection p k base x y *
          f (sphereRotationPlaneFlow plane t y).1 ∂normalizedSphereMeasure n
    rw [sphereRotationPlaneFlow,
      normalizedFunctionZonalKernelValue_sphereTwoReflectionRotation]
    exact normalizedFunctionZonalKernelValue_eq_integral_section p k base x
      (fun y ↦ f (sphereRotationPlaneFlow plane t y).1)

/-- Exact one-letter commutation, stated directly for the ambient polynomial-valued kernel
output. -/
theorem spherePlaneRotationValue_normalizedFunctionZonalKernelValue {n : ℕ}
    (hn : 2 ≤ n) (p k : ℕ) (base : sphereSet n)
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    (plane : SphereRotationPlane n) (x : sphereSet n) :
    spherePlaneRotationValue
        (fun z ↦ normalizedFunctionZonalKernelValue p k base (fun y ↦ f y.1) z)
        plane x.1 =
      normalizedFunctionZonalKernelValue p k base
        (fun y ↦ spherePlaneRotationValue f plane y.1) x.1 := by
  let q := normalizedFunctionZonalKernelPolynomial p k base (fun y ↦ f y.1)
  have hv : Continuous (fun y : sphereSet n ↦ f y.1) :=
    hf.continuous.comp continuous_subtype_val
  have hcoeff : ZonalKernelCoeffIntegrable p k (fun y : sphereSet n ↦ f y.1) :=
    zonalKernelCoeffIntegrable_of_continuous (by omega) p k _ hv
      (zonalKernelCoeffContinuous p k)
  have hfun : (fun z ↦ normalizedFunctionZonalKernelValue p k base
      (fun y ↦ f y.1) z) = (fun z ↦ MvPolynomial.eval z q) := by
    funext z
    exact (eval_normalizedFunctionZonalKernelPolynomial p k base
      (fun y ↦ f y.1) hcoeff z).symm
  rw [hfun]
  have hq : ContDiff ℝ 1 (fun z ↦ MvPolynomial.eval z q) :=
    mvPolynomial_eval_contDiff q 1
  have hpoly := hasDerivAt_comp_sphereRotationPlaneFlow hq plane x 0
  have hvalue := hasDerivAt_normalizedFunctionZonalKernelValue_spherePlaneRotation
    hn p k base hf plane x
  have hpolyEq := hvalue.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ by
      exact eval_normalizedFunctionZonalKernelPolynomial p k base
        (fun y ↦ f y.1) hcoeff (sphereRotationPlaneFlow plane t x).1)
  simpa only [sphereRotationPlaneFlow_zero] using hpoly.unique hpolyEq

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
