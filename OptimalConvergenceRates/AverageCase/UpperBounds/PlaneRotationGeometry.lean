import OptimalConvergenceRates.AverageCase.UpperBounds.PlaneRotationWordCommutation

/-!
# Great-circle geometry for arbitrary plane rotations

Away from the parallel endpoints, the normalized transverse component of `y` relative to `x`
produces an oriented rotation plane whose positive and negative angular endpoints are exactly
`y` and its axial reflection through `x`.
-/

open Finset MvPolynomial Set
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan QuarticConvergence SphereBallTransfers

/-- Every nonparallel pair of sphere points determines an oriented plane realizing both points
in the axial-reflection pair as opposite points of one great-circle arc. -/
theorem exists_sphereRotationPlane_endpoints_of_dot_sq_ne_one {n : ℕ}
    (x y : sphereSet n)
    (hend : (dot y.1 x.1) ^ 2 ≠ 1) :
    ∃ plane : SphereRotationPlane n,
      sphereRotationPlaneFlow plane (sphereAngularDistance y x) x = y ∧
      sphereRotationPlaneFlow plane (-sphereAngularDistance y x) x =
        sphereAxialReflection x y := by
  let a : ℝ := dot y.1 x.1
  let s : ℝ := 1 - a ^ 2
  have ha : a ∈ Set.Icc (-1 : ℝ) 1 := sphereDot_mem_Icc y.2 x.2
  have hsnonneg : 0 ≤ s := by
    rw [show s = (1 - a) * (1 + a) by dsimp only [s]; ring]
    exact mul_nonneg (sub_nonneg.mpr ha.2) (by linarith [ha.1])
  have hsne : s ≠ 0 := by
    intro hs
    apply hend
    change a ^ 2 = 1
    dsimp only [s] at hs
    linarith
  have hspos : 0 < s := lt_of_le_of_ne hsnonneg (Ne.symm hsne)
  have hsqrtne : Real.sqrt s ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hspos)
  have hsqrtsq : (Real.sqrt s) ^ 2 = s := Real.sq_sqrt hsnonneg
  let u : Fin n → ℝ := fun i ↦ (y.1 i - a * x.1 i) / Real.sqrt s
  have hxnorm : ∑ i, x.1 i ^ 2 = 1 := by
    simpa [sphereSet, sphereQuadratic, pow_two] using x.2
  have hynorm : ∑ i, y.1 i ^ 2 = 1 := by
    simpa [sphereSet, sphereQuadratic, pow_two] using y.2
  have hxy : dot x.1 y.1 = a := by
    rw [dot_comm]
  have htrans : ∑ i, (y.1 i - a * x.1 i) ^ 2 = s := by
    have hcross :
        (∑ i, 2 * a * (y.1 i * x.1 i)) =
          2 * a * (∑ i, y.1 i * x.1 i) := by
      simpa using (Finset.mul_sum Finset.univ
        (fun i ↦ y.1 i * x.1 i) (2 * a)).symm
    have hsquare :
        (∑ i, a ^ 2 * x.1 i ^ 2) = a ^ 2 * (∑ i, x.1 i ^ 2) := by
      simpa using (Finset.mul_sum Finset.univ
        (fun i ↦ x.1 i ^ 2) (a ^ 2)).symm
    calc
      (∑ i, (y.1 i - a * x.1 i) ^ 2) =
          ∑ i, (y.1 i ^ 2 - 2 * a * (y.1 i * x.1 i) +
            a ^ 2 * x.1 i ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _hi
        ring
      _ = (∑ i, y.1 i ^ 2) -
          2 * a * (∑ i, y.1 i * x.1 i) +
          a ^ 2 * (∑ i, x.1 i ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hcross, hsquare]
      _ = s := by
        rw [hynorm, hxnorm]
        dsimp only [a, dot, s]
        ring
  have horthNum : ∑ i, x.1 i * (y.1 i - a * x.1 i) = 0 := by
    calc
      (∑ i, x.1 i * (y.1 i - a * x.1 i)) =
          ∑ i, (x.1 i * y.1 i - a * x.1 i ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _hi
        ring
      _ = (∑ i, x.1 i * y.1 i) - (∑ i, a * x.1 i ^ 2) := by
        rw [Finset.sum_sub_distrib]
      _ = (∑ i, x.1 i * y.1 i) - a * (∑ i, x.1 i ^ 2) := by
        simpa using (Finset.mul_sum Finset.univ
          (fun i ↦ x.1 i ^ 2) a).symm
      _ = 0 := by rw [show (∑ i, x.1 i * y.1 i) = a by exact hxy, hxnorm]; ring
  have horth : dot x.1 u = 0 := by
    calc
      dot x.1 u = ∑ i, (x.1 i * (y.1 i - a * x.1 i)) / Real.sqrt s := by
        apply Finset.sum_congr rfl
        intro i _hi
        dsimp only [dot, u]
        ring
      _ = (∑ i, x.1 i * (y.1 i - a * x.1 i)) / Real.sqrt s := by
        rw [Finset.sum_div]
      _ = 0 := by rw [horthNum, zero_div]
  have hunorm : ∑ i, u i ^ 2 = 1 := by
    calc
      (∑ i, u i ^ 2) =
          ∑ i, (y.1 i - a * x.1 i) ^ 2 / (Real.sqrt s) ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _hi
        dsimp only [u]
        ring
      _ = (∑ i, (y.1 i - a * x.1 i) ^ 2) / (Real.sqrt s) ^ 2 := by
        rw [Finset.sum_div]
      _ = 1 := by rw [htrans, hsqrtsq, div_self hsne]
  let tangent : sphereSet n := ⟨u, by
    simpa only [sphereSet, sphereQuadratic, map_sum, map_pow, eval_X,
      Set.mem_ofPred_eq] using hunorm⟩
  let plane : SphereRotationPlane n :=
    { axis := x
      tangent := tangent
      orthogonal := horth }
  have hreverse : dot tangent.1 x.1 = 0 := by
    rw [dot_comm]
    exact horth
  have hcos : Real.cos (sphereAngularDistance y x) = a := by
    exact cos_sphereAngularDistance y x
  have hsin : Real.sin (sphereAngularDistance y x) = Real.sqrt s := by
    rw [sphereAngularDistance, Real.sin_arccos]
    rfl
  refine ⟨plane, ?_, ?_⟩
  · apply Subtype.ext
    funext i
    rw [sphereRotationPlaneFlow_apply]
    change x.1 i + (Real.cos (sphereAngularDistance y x) - 1) *
        (dot x.1 x.1 * x.1 i + dot tangent.1 x.1 * tangent.1 i) +
      Real.sin (sphereAngularDistance y x) *
        (dot x.1 x.1 * tangent.1 i - dot tangent.1 x.1 * x.1 i) = y.1 i
    rw [dot_sphere_self, hreverse, hcos, hsin]
    dsimp only [tangent, u]
    simp only [one_mul, zero_mul, add_zero, sub_zero]
    field_simp [hsqrtne]
    ring
  · apply Subtype.ext
    funext i
    rw [sphereRotationPlaneFlow_apply, sphereAxialReflection_coe]
    unfold sphereAxialReflectionRaw
    change x.1 i + (Real.cos (-sphereAngularDistance y x) - 1) *
        (dot x.1 x.1 * x.1 i + dot tangent.1 x.1 * tangent.1 i) +
      Real.sin (-sphereAngularDistance y x) *
        (dot x.1 x.1 * tangent.1 i - dot tangent.1 x.1 * x.1 i) =
      2 * a * x.1 i - y.1 i
    rw [dot_sphere_self, hreverse, Real.cos_neg, Real.sin_neg, hcos, hsin]
    dsimp only [tangent, u]
    simp only [one_mul, zero_mul, add_zero, sub_zero]
    field_simp [hsqrtne]
    ring

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
