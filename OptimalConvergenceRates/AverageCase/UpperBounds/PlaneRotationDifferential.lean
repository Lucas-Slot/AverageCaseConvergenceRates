import OptimalConvergenceRates.AverageCase.UpperBounds.PlaneRotationFlow

/-!
# Differential identities for arbitrary plane rotations
-/

open Finset MvPolynomial
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan QuarticConvergence SphereBallTransfers

lemma dot_add_right {n : ℕ} (x y z : Fin n → ℝ) :
    dot x (fun i ↦ y i + z i) = dot x y + dot x z := by
  unfold dot
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _hi
  ring

lemma dot_sub_right {n : ℕ} (x y z : Fin n → ℝ) :
    dot x (fun i ↦ y i - z i) = dot x y - dot x z := by
  unfold dot
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _hi
  ring

lemma dot_comm {n : ℕ} (x y : Fin n → ℝ) : dot x y = dot y x := by
  unfold dot
  apply Finset.sum_congr rfl
  intro i _hi
  ring

lemma dot_sphere_self {n : ℕ} (x : sphereSet n) : dot x.1 x.1 = 1 := by
  have hx : ∑ i, x.1 i ^ 2 = 1 := by
    simpa only [sphereSet, sphereQuadratic, map_sum, map_pow, eval_X,
      Set.mem_ofPred_eq] using x.2
  unfold dot
  calc
    (∑ i, x.1 i * x.1 i) = ∑ i, x.1 i ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _hi
      ring
    _ = 1 := hx

/-- Dot product of the rotated point with the first plane axis. -/
theorem dot_axis_sphereRotationPlaneFlow {n : ℕ}
    (plane : SphereRotationPlane n) (t : ℝ) (z : sphereSet n) :
    dot plane.axis.1 (sphereRotationPlaneFlow plane t z).1 =
      Real.cos t * dot plane.axis.1 z.1 -
        Real.sin t * dot plane.tangent.1 z.1 := by
  let alpha : ℝ := dot plane.axis.1 z.1
  let beta : ℝ := dot plane.tangent.1 z.1
  have hflow : (sphereRotationPlaneFlow plane t z).1 = fun i ↦
      z.1 i + (Real.cos t - 1) *
          (alpha * plane.axis.1 i + beta * plane.tangent.1 i) +
        Real.sin t *
          (alpha * plane.tangent.1 i - beta * plane.axis.1 i) := by
    funext i
    exact sphereRotationPlaneFlow_apply plane t z i
  rw [hflow]
  change dot plane.axis.1
      (fun i ↦ (z.1 i +
        (Real.cos t - 1) *
          (alpha * plane.axis.1 i + beta * plane.tangent.1 i) +
        Real.sin t *
          (alpha * plane.tangent.1 i - beta * plane.axis.1 i))) = _
  rw [dot_add_right, dot_add_right,
    Kostlan.dot_const_mul, Kostlan.dot_const_mul,
    dot_add_right, dot_sub_right,
    Kostlan.dot_const_mul, Kostlan.dot_const_mul,
    dot_sphere_self, plane.orthogonal]
  have hreverse : dot plane.axis.1 plane.tangent.1 = 0 := plane.orthogonal
  rw [Kostlan.dot_const_mul, Kostlan.dot_const_mul, hreverse, dot_sphere_self]
  dsimp [alpha, beta]
  ring

/-- Dot product of the rotated point with the second plane axis. -/
theorem dot_tangent_sphereRotationPlaneFlow {n : ℕ}
    (plane : SphereRotationPlane n) (t : ℝ) (z : sphereSet n) :
    dot plane.tangent.1 (sphereRotationPlaneFlow plane t z).1 =
      Real.sin t * dot plane.axis.1 z.1 +
        Real.cos t * dot plane.tangent.1 z.1 := by
  let alpha : ℝ := dot plane.axis.1 z.1
  let beta : ℝ := dot plane.tangent.1 z.1
  have hflow : (sphereRotationPlaneFlow plane t z).1 = fun i ↦
      z.1 i + (Real.cos t - 1) *
          (alpha * plane.axis.1 i + beta * plane.tangent.1 i) +
        Real.sin t *
          (alpha * plane.tangent.1 i - beta * plane.axis.1 i) := by
    funext i
    exact sphereRotationPlaneFlow_apply plane t z i
  rw [hflow]
  change dot plane.tangent.1
      (fun i ↦ (z.1 i +
        (Real.cos t - 1) *
          (alpha * plane.axis.1 i + beta * plane.tangent.1 i) +
        Real.sin t *
          (alpha * plane.tangent.1 i - beta * plane.axis.1 i))) = _
  rw [dot_add_right, dot_add_right,
    Kostlan.dot_const_mul, Kostlan.dot_const_mul,
    dot_add_right, dot_sub_right,
    Kostlan.dot_const_mul, Kostlan.dot_const_mul,
    dot_sphere_self]
  have hreverse : dot plane.tangent.1 plane.axis.1 = 0 := by
    rw [dot_comm]
    exact plane.orthogonal
  rw [Kostlan.dot_const_mul, Kostlan.dot_const_mul, dot_sphere_self, hreverse]
  dsimp [alpha, beta]
  ring

@[simp] theorem sphereRotationPlaneFlow_zero {n : ℕ}
    (plane : SphereRotationPlane n) (z : sphereSet n) :
    sphereRotationPlaneFlow plane 0 z = z := by
  apply Subtype.ext
  funext i
  simp [sphereRotationPlaneFlow_apply]

/-- Velocity of the arbitrary plane rotation at every time. -/
theorem hasDerivAt_sphereRotationPlaneFlow {n : ℕ}
    (plane : SphereRotationPlane n) (z : sphereSet n) (t : ℝ) :
    HasDerivAt (fun s ↦ (sphereRotationPlaneFlow plane s z).1)
      (sphereRotationPlaneVector plane (sphereRotationPlaneFlow plane t z).1) t := by
  rw [hasDerivAt_pi]
  intro i
  let A : ℝ := dot plane.axis.1 z.1 * plane.axis.1 i +
    dot plane.tangent.1 z.1 * plane.tangent.1 i
  let B : ℝ := dot plane.axis.1 z.1 * plane.tangent.1 i -
    dot plane.tangent.1 z.1 * plane.axis.1 i
  have hcurve : HasDerivAt
      (fun s : ℝ ↦ z.1 i + (Real.cos s - 1) * A + Real.sin s * B)
      ((-Real.sin t) * A + Real.cos t * B) t := by
    convert ((hasDerivAt_const (x := t) (z.1 i)).add
      (((Real.hasDerivAt_cos t).sub_const 1).mul_const A)).add
        ((Real.hasDerivAt_sin t).mul_const B) using 1 <;> ring
  have hcurveFlow : HasDerivAt
      (fun s ↦ (sphereRotationPlaneFlow plane s z).1 i)
      ((-Real.sin t) * A + Real.cos t * B) t := by
    apply hcurve.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun s ↦ by
      change (sphereRotationPlaneFlow plane s z).1 i =
        z.1 i + (Real.cos s - 1) * A + Real.sin s * B
      exact sphereRotationPlaneFlow_apply plane s z i
  apply hcurveFlow.congr_deriv
  change (-Real.sin t) * A + Real.cos t * B =
    dot plane.axis.1 (sphereRotationPlaneFlow plane t z).1 * plane.tangent.1 i -
      dot plane.tangent.1 (sphereRotationPlaneFlow plane t z).1 * plane.axis.1 i
  rw [dot_axis_sphereRotationPlaneFlow,
    dot_tangent_sphereRotationPlaneFlow]
  dsimp [A, B]
  ring

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
