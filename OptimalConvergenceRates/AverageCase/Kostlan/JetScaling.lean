import OptimalConvergenceRates.AverageCase.Kostlan.Jets

/-!
# Homogeneity of spherical jets

The gradient and tangent Hessian are coefficient-linear.  These lemmas make the scaling
used in the raw-to-normalized small-Hessian reduction explicit.
-/

open Finset MvPolynomial
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace Kostlan

theorem dot_const_mul {n : ℕ} (c : ℝ) (x y : Fin n → ℝ) :
    dot x (fun i ↦ c * y i) = c * dot x y := by
  unfold dot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem tangentProject_const_mul {n : ℕ} (c : ℝ) (x y : Fin n → ℝ) :
    tangentProject x (fun i ↦ c * y i) = fun i ↦ c * tangentProject x y i := by
  funext i
  rw [tangentProject, tangentProject, dot_const_mul]
  ring

theorem euclideanNorm_const_mul {n : ℕ} (c : ℝ) (y : Fin n → ℝ) :
    euclideanNorm (fun i ↦ c * y i) = |c| * euclideanNorm y := by
  rw [euclideanNorm, euclideanNorm]
  have hsum : (∑ i, (c * y i) ^ 2) = c ^ 2 * ∑ i, y i ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem Form.ambientGradient_smul {n D : ℕ} (c : ℝ) (G : Form n D)
    (x : Fin n → ℝ) :
    (c • G).ambientGradient x = fun i ↦ c * G.ambientGradient x i := by
  funext i
  simp [Form.ambientGradient, Form.toMvPolynomial_smul, pderiv_C_mul]

theorem Form.ambientHessian_smul {n D : ℕ} (c : ℝ) (G : Form n D)
    (x : Fin n → ℝ) :
    (c • G).ambientHessian x = fun i j ↦ c * G.ambientHessian x i j := by
  funext i j
  simp [Form.ambientHessian, Form.toMvPolynomial_smul, pderiv_C_mul]

theorem Form.sphereGradient_smul {n D : ℕ} (c : ℝ) (G : Form n D)
    (x : Fin n → ℝ) :
    (c • G).sphereGradient x = fun i ↦ c * G.sphereGradient x i := by
  rw [Form.sphereGradient, Form.sphereGradient, Form.ambientGradient_smul,
    tangentProject_const_mul]

theorem Form.radialDerivative_smul {n D : ℕ} (c : ℝ) (G : Form n D)
    (x : Fin n → ℝ) :
    (c • G).radialDerivative x = c * G.radialDerivative x := by
  rw [Form.radialDerivative, Form.radialDerivative, Form.ambientGradient_smul,
    dot_const_mul]

theorem Form.tangentHessianApply_smul {n D : ℕ} (c : ℝ) (G : Form n D)
    (x v : Fin n → ℝ) :
    (c • G).tangentHessianApply x v = fun i ↦ c * G.tangentHessianApply x v i := by
  simp only [Form.tangentHessianApply, Form.ambientHessian_smul,
    Form.radialDerivative_smul]
  rw [← tangentProject_const_mul]
  congr 1
  funext i
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> ring

/-- Nonnegative coefficient scaling multiplies the small-Hessian threshold by the same factor. -/
theorem smallCriticalHessian_smul {n D : ℕ} {c eps : ℝ} (hc : 0 ≤ c)
    {G : Form n D} (h : SmallCriticalHessian G eps) :
    SmallCriticalHessian (c • G) (c * eps) := by
  obtain ⟨x, v, hx, hv, hxv, hgrad, hhess⟩ := h
  refine ⟨x, v, hx, hv, hxv, ?_, ?_⟩
  · rw [Form.sphereGradient_smul, hgrad]
    ext i
    simp
  · rw [Form.tangentHessianApply_smul, euclideanNorm_const_mul,
      abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left hhess hc

end Kostlan
end AverageCase
end OptimalConvergenceRates

end
