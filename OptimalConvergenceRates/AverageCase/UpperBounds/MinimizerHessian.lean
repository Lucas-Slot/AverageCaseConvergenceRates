import OptimalConvergenceRates.AverageCase.UpperBounds.SphereMinimaGeometry
import OptimalConvergenceRates.AverageCase.UpperBounds.SecondOrderFermat
import OptimalConvergenceRates.AverageCase.UpperBounds.PlaneRotationCommutation
import OptimalConvergenceRates.AverageCase.UpperBounds.RationalChartCritical

/-!
# Tangent Hessians at sphere minimizers

Great-circle differentiation identifies the intrinsic tangent Hessian at a sphere minimizer
with a nonnegative second derivative.
-/

open MvPolynomial Set Finset
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan QuarticConvergence SphereBallTransfers

@[simp]
theorem sphereRotationPlaneVector_axis {n : ℕ} (plane : SphereRotationPlane n) :
    sphereRotationPlaneVector plane plane.axis.1 = plane.tangent.1 := by
  funext i
  have hreverse : dot plane.tangent.1 plane.axis.1 = 0 := by
    rw [dot_comm]
    exact plane.orthogonal
  simp [sphereRotationPlaneVector, dot_sphere_self, hreverse]

@[simp]
theorem sphereRotationPlaneVector_tangent {n : ℕ} (plane : SphereRotationPlane n) :
    sphereRotationPlaneVector plane plane.tangent.1 = fun i ↦ -plane.axis.1 i := by
  funext i
  simp [sphereRotationPlaneVector, dot_sphere_self, plane.orthogonal]

theorem contDiff_sphereRotationPlaneFlow_axis {n : ℕ}
    (plane : SphereRotationPlane n) :
    ContDiff ℝ ⊤ (fun r ↦ (sphereRotationPlaneFlow plane r plane.axis).1) := by
  rw [contDiff_pi]
  intro i
  have heq : (fun r ↦ (sphereRotationPlaneFlow plane r plane.axis).1 i) =
      (fun r ↦ plane.axis.1 i + (Real.cos r - 1) *
          (dot plane.axis.1 plane.axis.1 * plane.axis.1 i +
            dot plane.tangent.1 plane.axis.1 * plane.tangent.1 i) +
        Real.sin r *
          (dot plane.axis.1 plane.axis.1 * plane.tangent.1 i -
            dot plane.tangent.1 plane.axis.1 * plane.axis.1 i)) := by
    funext r
    exact sphereRotationPlaneFlow_apply plane r plane.axis i
  rw [heq]
  fun_prop

/-- At a sphere minimizer, the intrinsic tangent Hessian has nonnegative quadratic form. -/
theorem minimizer_tangentHessian_quadratic_nonneg {n D : ℕ}
    (G : Form n D) {x v : Fin n → ℝ}
    (hx : x ∈ sphereMinimizerSet G.toMvPolynomial)
    (hv : euclideanNorm v = 1) (horth : dot x v = 0) :
    0 ≤ dot (G.tangentHessianApply x v) v := by
  have hvsphere : v ∈ sphereSet n := by
    have hvsum := sum_sq_eq_one_of_euclideanNorm_eq_one hv
    simpa only [sphereSet, sphereQuadratic, map_sum, map_pow, eval_X,
      Set.mem_ofPred_eq] using hvsum
  let plane : SphereRotationPlane n :=
    { axis := ⟨x, hx.1⟩
      tangent := ⟨v, hvsphere⟩
      orthogonal := horth }
  let Y : ℝ → (Fin n → ℝ) :=
    fun r ↦ (sphereRotationPlaneFlow plane r plane.axis).1
  let V : ℝ → (Fin n → ℝ) := fun r ↦ sphereRotationPlaneVector plane (Y r)
  let H : ℝ → ℝ := fun r ↦ G.eval (Y r)
  let H₁ : ℝ → ℝ := fun r ↦ dot (G.ambientGradient (Y r)) (V r)
  have hY (r : ℝ) : HasDerivAt Y (V r) r := by
    exact hasDerivAt_sphereRotationPlaneFlow plane plane.axis r
  have hH (r : ℝ) : HasDerivAt H (H₁ r) r := by
    have hcomp :=
      (QuarticConvergence.hasFDerivAt_mvPolynomial_eval G.toMvPolynomial (Y r)).comp_hasDerivAt
        r (hY r)
    simpa [H, H₁, V, Form.eval, Function.comp_def,
      QuarticConvergence.mvPolynomialEvalFDeriv,
      Form.ambientGradient, dot, mul_comm] using hcomp
  have hgrad (r : ℝ) : HasDerivAt
      (fun s ↦ G.ambientGradient (Y s))
      (ambientGradientDifferential G (Y r) (V r)) r :=
    (hasFDerivAt_ambientGradient G (Y r)).comp_hasDerivAt r (hY r)
  have hV (r : ℝ) : HasDerivAt V
      (sphereRotationPlaneVector plane (V r)) r := by
    have hcomp :=
      (sphereRotationPlaneCLM plane).hasFDerivAt.comp_hasDerivAt r (hY r)
    convert hcomp using 1 <;> rfl
  have hH₁ (r : ℝ) : HasDerivAt H₁
      (dot (ambientGradientDifferential G (Y r) (V r)) (V r) +
        dot (G.ambientGradient (Y r)) (sphereRotationPlaneVector plane (V r))) r := by
    exact hasDerivAt_dot (hgrad r) (hV r)
  have hHcont : ContDiff ℝ 2 H := by
    have hYcont : ContDiff ℝ 2 Y :=
      (contDiff_sphereRotationPlaneFlow_axis plane).of_le (by norm_num)
    exact (mvPolynomial_eval_contDiff G.toMvPolynomial 2).comp hYcont
  have hmin : IsLocalMin H 0 := by
    apply Filter.Eventually.of_forall
    intro r
    change G.eval (Y 0) ≤ G.eval (Y r)
    have hYzero : Y 0 = x := by
      simp [Y, plane]
    rw [hYzero]
    change MvPolynomial.eval x G.toMvPolynomial ≤
      MvPolynomial.eval (Y r) G.toMvPolynomial
    rw [hx.2]
    exact spherePolyMin_le_eval G.toMvPolynomial _
      (sphereRotationPlaneFlow plane r plane.axis).2
  have hsecondNonneg := iteratedDeriv_two_nonneg_of_isLocalMin hHcont hmin
  have hderivH : deriv H = H₁ := by
    funext r
    exact (hH r).deriv
  have hsecond : iteratedDeriv 2 H 0 =
      dot (ambientGradientDifferential G x v) v - dot (G.ambientGradient x) x := by
    have hYzero : Y 0 = x := by simp [Y, plane]
    have hVzero : V 0 = v := by
      rw [show V 0 = sphereRotationPlaneVector plane (Y 0) by rfl, hYzero]
      change sphereRotationPlaneVector plane plane.axis.1 = plane.tangent.1
      exact sphereRotationPlaneVector_axis plane
    have hVtangent : sphereRotationPlaneVector plane v = fun i ↦ -x i := by
      change sphereRotationPlaneVector plane plane.tangent.1 = fun i ↦ -plane.axis.1 i
      exact sphereRotationPlaneVector_tangent plane
    calc
      iteratedDeriv 2 H 0 = deriv (iteratedDeriv 1 H) 0 := by
        rw [show 2 = 1 + 1 by omega, iteratedDeriv_succ]
      _ = deriv H₁ 0 := by rw [iteratedDeriv_one, hderivH]
      _ = dot (ambientGradientDifferential G (Y 0) (V 0)) (V 0) +
          dot (G.ambientGradient (Y 0))
            (sphereRotationPlaneVector plane (V 0)) := (hH₁ 0).deriv
      _ = dot (ambientGradientDifferential G x v) v -
          dot (G.ambientGradient x) x := by
        rw [hYzero, hVzero]
        rw [hVtangent]
        unfold dot
        simp only [mul_neg]
        rw [Finset.sum_neg_distrib]
        ring
  rw [hsecond] at hsecondNonneg
  rw [dot_tangentHessianApply_of_tangent G x v v horth horth]
  simp only [Form.radialDerivative]
  unfold dot at hsecondNonneg ⊢
  have hvsum : ∑ i, v i ^ 2 = 1 :=
    sum_sq_eq_one_of_euclideanNorm_eq_one hv
  have hrow (i : Fin n) :
      (∑ j, (G.ambientHessian x i j -
        if i = j then ∑ k, x k * G.ambientGradient x k else 0) * v j) =
      (∑ j, G.ambientHessian x i j * v j) -
        (∑ k, x k * G.ambientGradient x k) * v i := by
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib]
    congr 1
    simp
  simp_rw [hrow, sub_mul]
  rw [Finset.sum_sub_distrib]
  have hradial :
      (∑ i, ((∑ k, x k * G.ambientGradient x k) * v i) * v i) =
        (∑ k, x k * G.ambientGradient x k) * ∑ i, v i ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    ring
  rw [hradial, hvsum, mul_one]
  simp only [ambientGradientDifferential_apply] at hsecondNonneg
  have hdotcomm : (∑ k, x k * G.ambientGradient x k) =
      ∑ k, G.ambientGradient x k * x k := by
    apply Finset.sum_congr rfl
    intro k _hk
    ring
  rw [hdotcomm]
  exact hsecondNonneg

/-- At a sphere minimizer, the intrinsic tangent Hessian has nonnegative quadratic form in
every tangent direction, without a normalization assumption. -/
theorem minimizer_tangentHessian_quadratic_nonneg_of_tangent {n D : ℕ}
    (G : Form n D) {x v : Fin n → ℝ}
    (hx : x ∈ sphereMinimizerSet G.toMvPolynomial)
    (horth : dot x v = 0) :
    0 ≤ dot (G.tangentHessianApply x v) v := by
  by_cases hvzero : v = 0
  · simp [hvzero, dot, Form.tangentHessianApply, tangentProject]
  let c := euclideanNorm v
  have hcne : c ≠ 0 := by
    intro hczero
    have hsum : ∑ i, v i ^ 2 = 0 := by
      apply (Real.sqrt_eq_zero (Finset.sum_nonneg fun i _ ↦ sq_nonneg (v i))).mp
      simpa [c, euclideanNorm] using hczero
    have hall (i : Fin n) : v i ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (v j)).mp hsum i
        (Finset.mem_univ i)
    apply hvzero
    funext i
    exact sq_eq_zero_iff.mp (hall i)
  have hcpos : 0 < c := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hcne)
  let u : Fin n → ℝ := fun i ↦ c⁻¹ * v i
  have hunorm : euclideanNorm u = 1 := by
    rw [show u = fun i ↦ c⁻¹ * v i by rfl, euclideanNorm_const_mul,
      abs_of_pos (inv_pos.mpr hcpos), inv_mul_cancel₀ hcne]
  have huorth : dot x u = 0 := by
    rw [show u = fun i ↦ c⁻¹ * v i by rfl, dot_const_mul, horth, mul_zero]
  have hunit := minimizer_tangentHessian_quadratic_nonneg G hx hunorm huorth
  have hveq : v = fun i ↦ c * u i := by
    funext i
    dsimp [u]
    field_simp
  rw [hveq, Form.tangentHessianApply_const_mul]
  unfold dot at hunit ⊢
  calc
    0 ≤ c ^ 2 * ∑ i, G.tangentHessianApply x u i * u i :=
      mul_nonneg (sq_nonneg c) hunit
    _ = ∑ i, (c * G.tangentHessianApply x u i) * (c * u i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _hi
      ring

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
