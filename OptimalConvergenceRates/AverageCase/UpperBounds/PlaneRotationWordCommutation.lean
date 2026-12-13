import OptimalConvergenceRates.AverageCase.UpperBounds.PlaneRotationCommutation

/-!
# Ordered arbitrary-plane rotation words

Words retain their order. The normalized zonal kernel and its residual commute exactly with
every word for which the source has the required finite differentiability.
-/

open MvPolynomial

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan QuarticConvergence SphereBallTransfers

/-- Ordered arbitrary-plane rotation derivatives; the head acts last. -/
def spherePlaneRotationWordValue {n : ℕ} :
    List (SphereRotationPlane n) → ((Fin n → ℝ) → ℝ) → ((Fin n → ℝ) → ℝ)
  | [], f => f
  | plane :: word, f =>
      spherePlaneRotationValue (spherePlaneRotationWordValue word f) plane

/-- A word of length `r` consumes exactly `r` derivatives. -/
theorem contDiff_spherePlaneRotationWordValue {n q : ℕ}
    (word : List (SphereRotationPlane n)) {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ (q + word.length) f) :
    ContDiff ℝ q (spherePlaneRotationWordValue word f) := by
  induction word generalizing q f with
  | nil => simpa [spherePlaneRotationWordValue] using hf
  | cons plane word ih =>
      apply contDiff_spherePlaneRotationValue_nat
      apply ih
      simpa only [List.length_cons, Nat.cast_add, Nat.cast_one,
        add_assoc, add_comm, add_left_comm] using hf

/-- Two C1 ambient functions agreeing on the sphere have the same derivative along every
sphere-plane rotation. -/
theorem spherePlaneRotationValue_eq_of_eq_on_sphere {n : ℕ}
    {f g : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (heq : ∀ z : sphereSet n, f z.1 = g z.1)
    (plane : SphereRotationPlane n) (x : sphereSet n) :
    spherePlaneRotationValue f plane x.1 =
      spherePlaneRotationValue g plane x.1 := by
  have hfd := hasDerivAt_comp_sphereRotationPlaneFlow hf plane x 0
  have hgd := hasDerivAt_comp_sphereRotationPlaneFlow hg plane x 0
  have hfdEq := hgd.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ heq (sphereRotationPlaneFlow plane t x))
  simpa only [sphereRotationPlaneFlow_zero] using hfd.unique hfdEq

/-- Every normalized kernel output is an ambient polynomial and hence has arbitrary finite
regularity when its continuous source supplies coefficient integrability. -/
theorem contDiff_normalizedFunctionZonalKernelValue {n q : ℕ}
    (hn : 2 ≤ n) (p k : ℕ) (base : sphereSet n)
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 0 f) :
    ContDiff ℝ q
      (fun z ↦ normalizedFunctionZonalKernelValue p k base (fun y ↦ f y.1) z) := by
  let P := normalizedFunctionZonalKernelPolynomial p k base (fun y ↦ f y.1)
  have hv : Continuous (fun y : sphereSet n ↦ f y.1) :=
    hf.continuous.comp continuous_subtype_val
  have hcoeff : ZonalKernelCoeffIntegrable p k (fun y : sphereSet n ↦ f y.1) :=
    zonalKernelCoeffIntegrable_of_continuous (by omega) p k _ hv
      (zonalKernelCoeffContinuous p k)
  have hfun : (fun z ↦ normalizedFunctionZonalKernelValue p k base
      (fun y ↦ f y.1) z) = (fun z ↦ MvPolynomial.eval z P) := by
    funext z
    exact (eval_normalizedFunctionZonalKernelPolynomial p k base
      (fun y ↦ f y.1) hcoeff z).symm
  rw [hfun]
  exact mvPolynomial_eval_contDiff P q

/-- Exact normalized-kernel commutation with every ordered arbitrary-plane word. -/
theorem spherePlaneRotationWordValue_normalizedFunctionZonalKernelValue
    {n : ℕ} (hn : 2 ≤ n) (p k : ℕ) (base : sphereSet n)
    (word : List (SphereRotationPlane n))
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ word.length f)
    (x : sphereSet n) :
    spherePlaneRotationWordValue word
        (fun z ↦ normalizedFunctionZonalKernelValue p k base (fun y ↦ f y.1) z)
        x.1 =
      normalizedFunctionZonalKernelValue p k base
        (fun y ↦ spherePlaneRotationWordValue word f y.1) x.1 := by
  induction word generalizing f x with
  | nil => rfl
  | cons plane word ih =>
      let Kf : (Fin n → ℝ) → ℝ := fun z ↦
        normalizedFunctionZonalKernelValue p k base (fun y ↦ f y.1) z
      let g : (Fin n → ℝ) → ℝ := spherePlaneRotationWordValue word f
      let Kg : (Fin n → ℝ) → ℝ := fun z ↦
        normalizedFunctionZonalKernelValue p k base (fun y ↦ g y.1) z
      have hfTail : ContDiff ℝ word.length f := hf.of_le (by simp)
      have hg : ContDiff ℝ 1 g := by
        dsimp [g]
        apply contDiff_spherePlaneRotationWordValue word
        simpa only [List.length_cons, Nat.cast_add, Nat.cast_one,
          add_assoc, add_comm, add_left_comm] using hf
      have hKf : ContDiff ℝ (1 + word.length) Kf := by
        dsimp [Kf]
        exact contDiff_normalizedFunctionZonalKernelValue hn p k base
          (hf.of_le (by simp))
      have hleft : ContDiff ℝ 1 (spherePlaneRotationWordValue word Kf) := by
        apply contDiff_spherePlaneRotationWordValue word
        exact hKf
      have hKg : ContDiff ℝ 1 Kg := by
        dsimp [Kg]
        exact contDiff_normalizedFunctionZonalKernelValue hn p k base
          (hg.of_le (by norm_num))
      have hsphere : ∀ z : sphereSet n,
          spherePlaneRotationWordValue word Kf z.1 = Kg z.1 := by
        intro z
        exact ih hfTail z
      calc
        spherePlaneRotationWordValue (plane :: word) Kf x.1 =
            spherePlaneRotationValue
              (spherePlaneRotationWordValue word Kf) plane x.1 := rfl
        _ = spherePlaneRotationValue Kg plane x.1 :=
          spherePlaneRotationValue_eq_of_eq_on_sphere
            hleft hKg hsphere plane x
        _ = normalizedFunctionZonalKernelValue p k base
              (fun y ↦ spherePlaneRotationValue g plane y.1) x.1 :=
          spherePlaneRotationValue_normalizedFunctionZonalKernelValue
            hn p k base hg plane x
        _ = normalizedFunctionZonalKernelValue p k base
              (fun y ↦ spherePlaneRotationWordValue (plane :: word) f y.1) x.1 := rfl

/-- Ordered arbitrary-plane words preserve subtraction. -/
theorem spherePlaneRotationWordValue_sub {n : ℕ}
    (word : List (SphereRotationPlane n)) {f g : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ word.length f) (hg : ContDiff ℝ word.length g)
    (x : Fin n → ℝ) :
    spherePlaneRotationWordValue word (fun y ↦ f y - g y) x =
      spherePlaneRotationWordValue word f x -
        spherePlaneRotationWordValue word g x := by
  induction word generalizing f g x with
  | nil => rfl
  | cons plane word ih =>
      have hfOne : ContDiff ℝ 1 (spherePlaneRotationWordValue word f) := by
        apply contDiff_spherePlaneRotationWordValue word
        simpa only [List.length_cons, Nat.cast_add, Nat.cast_one, add_comm] using hf
      have hgOne : ContDiff ℝ 1 (spherePlaneRotationWordValue word g) := by
        apply contDiff_spherePlaneRotationWordValue word
        simpa only [List.length_cons, Nat.cast_add, Nat.cast_one, add_comm] using hg
      have htail : spherePlaneRotationWordValue word (fun y ↦ f y - g y) =
          fun y ↦ spherePlaneRotationWordValue word f y -
            spherePlaneRotationWordValue word g y := by
        funext y
        exact ih (hf.of_le (by simp)) (hg.of_le (by simp)) y
      simp only [spherePlaneRotationWordValue]
      rw [htail]
      unfold spherePlaneRotationValue
      have hfd : DifferentiableAt ℝ (spherePlaneRotationWordValue word f) x :=
        (hfOne.differentiable (by norm_num)).differentiableAt
      have hgd : DifferentiableAt ℝ (spherePlaneRotationWordValue word g) x :=
        (hgOne.differentiable (by norm_num)).differentiableAt
      change (fderiv ℝ (spherePlaneRotationWordValue word f -
          spherePlaneRotationWordValue word g) x)
          (sphereRotationPlaneVector plane x) = _
      rw [fderiv_sub hfd hgd]
      rfl

/-- Exact residual commutation with every ordered arbitrary-plane word. -/
theorem spherePlaneRotationWordValue_kernelResidual {n : ℕ}
    (hn : 2 ≤ n) (p k : ℕ) (base : sphereSet n)
    (word : List (SphereRotationPlane n))
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ word.length f)
    (x : sphereSet n) :
    spherePlaneRotationWordValue word
        (fun z ↦ f z - normalizedFunctionZonalKernelValue p k base
          (fun y ↦ f y.1) z) x.1 =
      spherePlaneRotationWordValue word f x.1 -
        normalizedFunctionZonalKernelValue p k base
          (fun y ↦ spherePlaneRotationWordValue word f y.1) x.1 := by
  have hK : ContDiff ℝ word.length
      (fun z ↦ normalizedFunctionZonalKernelValue p k base (fun y ↦ f y.1) z) :=
    contDiff_normalizedFunctionZonalKernelValue hn p k base
      (hf.of_le (by simp))
  rw [spherePlaneRotationWordValue_sub word hf hK]
  congr 1
  exact spherePlaneRotationWordValue_normalizedFunctionZonalKernelValue
    hn p k base word hf x

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
