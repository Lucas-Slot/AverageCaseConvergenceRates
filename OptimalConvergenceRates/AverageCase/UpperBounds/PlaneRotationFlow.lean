import OptimalConvergenceRates.QuarticConvergence.PutinarCube.FilterRotationEquivariance
import OptimalConvergenceRates.AverageCase.Kostlan.JetScaling

/-!
# Rotations in an arbitrary oriented sphere plane

A plane is represented by an orthonormal pair of sphere points. Its one-parameter rotation is
the product of two axial reflections, exactly as for the existing coordinate-plane flow. This
coordinate-free version makes the geodesic used by the axial second-difference estimate itself
a permitted rotation generator.
-/

open Finset MvPolynomial
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan QuarticConvergence SphereBallTransfers

/-- An oriented orthonormal two-frame in the ambient coordinate space. -/
structure SphereRotationPlane (n : ℕ) where
  axis : sphereSet n
  tangent : sphereSet n
  orthogonal : dot axis.1 tangent.1 = 0

/-- Infinitesimal vector field of an oriented plane rotation. -/
def sphereRotationPlaneVector {n : ℕ} (plane : SphereRotationPlane n)
    (z : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ dot plane.axis.1 z * plane.tangent.1 i -
    dot plane.tangent.1 z * plane.axis.1 i

/-- The unit reflection axis at half the desired rotation angle. -/
def sphereRotationHalfAngleAxis {n : ℕ} (plane : SphereRotationPlane n)
    (t : ℝ) : sphereSet n :=
  ⟨fun i ↦ Real.cos (t / 2) * plane.axis.1 i +
      Real.sin (t / 2) * plane.tangent.1 i, by
    simp only [sphereSet, sphereQuadratic, map_sum, map_pow, eval_X,
      Set.mem_ofPred_eq]
    have hx : ∑ i, plane.axis.1 i ^ 2 = 1 := by
      simpa only [sphereSet, sphereQuadratic, map_sum, map_pow, eval_X,
        Set.mem_ofPred_eq] using plane.axis.2
    have hv : ∑ i, plane.tangent.1 i ^ 2 = 1 := by
      simpa only [sphereSet, sphereQuadratic, map_sum, map_pow, eval_X,
        Set.mem_ofPred_eq] using plane.tangent.2
    have horth : ∑ i, plane.axis.1 i * plane.tangent.1 i = 0 :=
      plane.orthogonal
    calc
      (∑ i, (Real.cos (t / 2) * plane.axis.1 i +
          Real.sin (t / 2) * plane.tangent.1 i) ^ 2) =
          Real.cos (t / 2) ^ 2 * (∑ i, plane.axis.1 i ^ 2) +
          2 * Real.cos (t / 2) * Real.sin (t / 2) *
            (∑ i, plane.axis.1 i * plane.tangent.1 i) +
          Real.sin (t / 2) ^ 2 * (∑ i, plane.tangent.1 i ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _hi
        ring
      _ = Real.cos (t / 2) ^ 2 + Real.sin (t / 2) ^ 2 := by
        rw [hx, hv, horth]
        ring
      _ = 1 := Real.cos_sq_add_sin_sq (t / 2)⟩

/-- Rotation through `t` in an arbitrary oriented sphere plane. -/
def sphereRotationPlaneFlow {n : ℕ} (plane : SphereRotationPlane n)
    (t : ℝ) (z : sphereSet n) : sphereSet n :=
  sphereTwoReflectionRotation (sphereRotationHalfAngleAxis plane t) plane.axis z
/-- Reflection through the first axis of a plane, in coordinates. -/
theorem sphereAxialReflection_planeAxis_apply {n : ℕ}
    (plane : SphereRotationPlane n) (z : sphereSet n) (i : Fin n) :
    (sphereAxialReflection plane.axis z).1 i =
      2 * dot plane.axis.1 z.1 * plane.axis.1 i - z.1 i := by
  change 2 * (∑ j, z.1 j * plane.axis.1 j) * plane.axis.1 i - z.1 i = _
  have hdot : (∑ j, z.1 j * plane.axis.1 j) =
      ∑ j, plane.axis.1 j * z.1 j := by
    apply Finset.sum_congr rfl
    intro j _hj
    ring
  rw [hdot]
  rfl

/-- Explicit ambient formula for an arbitrary oriented plane rotation. -/
theorem sphereRotationPlaneFlow_apply {n : ℕ}
    (plane : SphereRotationPlane n) (t : ℝ) (z : sphereSet n) (i : Fin n) :
    (sphereRotationPlaneFlow plane t z).1 i =
      z.1 i + (Real.cos t - 1) *
          (dot plane.axis.1 z.1 * plane.axis.1 i +
            dot plane.tangent.1 z.1 * plane.tangent.1 i) +
        Real.sin t *
          (dot plane.axis.1 z.1 * plane.tangent.1 i -
            dot plane.tangent.1 z.1 * plane.axis.1 i) := by
  let c : ℝ := Real.cos (t / 2)
  let s : ℝ := Real.sin (t / 2)
  let alpha : ℝ := dot plane.axis.1 z.1
  let beta : ℝ := dot plane.tangent.1 z.1
  have hx : ∑ j, plane.axis.1 j ^ 2 = 1 := by
    simpa only [sphereSet, sphereQuadratic, map_sum, map_pow, eval_X,
      Set.mem_ofPred_eq] using plane.axis.2
  have hv : ∑ j, plane.tangent.1 j ^ 2 = 1 := by
    simpa only [sphereSet, sphereQuadratic, map_sum, map_pow, eval_X,
      Set.mem_ofPred_eq] using plane.tangent.2
  have horth : ∑ j, plane.axis.1 j * plane.tangent.1 j = 0 :=
    plane.orthogonal
  have hfirst (j : Fin n) :
      (sphereAxialReflection plane.axis z).1 j =
        2 * alpha * plane.axis.1 j - z.1 j := by
    exact sphereAxialReflection_planeAxis_apply plane z j
  have hinner :
      (∑ j, (sphereAxialReflection plane.axis z).1 j *
        (sphereRotationHalfAngleAxis plane t).1 j) = alpha * c - beta * s := by
    simp_rw [hfirst]
    change (∑ j, (2 * alpha * plane.axis.1 j - z.1 j) *
      (c * plane.axis.1 j + s * plane.tangent.1 j)) = _
    have haz : ∑ j, plane.axis.1 j * z.1 j = alpha := by rfl
    have hva : ∑ j, plane.tangent.1 j * z.1 j = beta := by rfl
    calc
      (∑ j, (2 * alpha * plane.axis.1 j - z.1 j) *
          (c * plane.axis.1 j + s * plane.tangent.1 j)) =
          2 * alpha * c * (∑ j, plane.axis.1 j ^ 2) +
          2 * alpha * s * (∑ j, plane.axis.1 j * plane.tangent.1 j) -
          c * (∑ j, plane.axis.1 j * z.1 j) -
          s * (∑ j, plane.tangent.1 j * z.1 j) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
          ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _hj
        ring
      _ = alpha * c - beta * s := by
        rw [hx, horth, haz, hva]
        ring
  change 2 * (∑ j, (sphereAxialReflection plane.axis z).1 j *
      (sphereRotationHalfAngleAxis plane t).1 j) *
      (sphereRotationHalfAngleAxis plane t).1 i -
        (sphereAxialReflection plane.axis z).1 i = _
  rw [hinner, hfirst]
  change 2 * (alpha * c - beta * s) *
      (c * plane.axis.1 i + s * plane.tangent.1 i) -
      (2 * alpha * plane.axis.1 i - z.1 i) = _
  have hcos : Real.cos t = c ^ 2 - s ^ 2 := by
    calc
      Real.cos t = Real.cos (2 * (t / 2)) := by congr 1 <;> ring
      _ = _ := Real.cos_two_mul' (t / 2)
  have hsin : Real.sin t = 2 * s * c := by
    calc
      Real.sin t = Real.sin (2 * (t / 2)) := by congr 1 <;> ring
      _ = _ := Real.sin_two_mul (t / 2)
  have hunit : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]
    nlinarith [Real.sin_sq_add_cos_sq (t / 2)]
  dsimp [alpha, beta] at *
  rw [hcos, hsin]
  linear_combination
    (dot plane.axis.1 z.1 * plane.axis.1 i -
      dot plane.tangent.1 z.1 * plane.tangent.1 i) * hunit
end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
