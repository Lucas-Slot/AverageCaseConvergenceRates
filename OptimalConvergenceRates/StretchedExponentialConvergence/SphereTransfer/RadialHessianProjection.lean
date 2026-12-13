import OptimalConvergenceRates.StretchedExponentialConvergence.SphereTransfer.RadialHessianAlgebra

/-! # Orthogonal radial and tangential splitting of the homogeneous Hessian -/

noncomputable section

open MvPolynomial Finset Matrix
open scoped BigOperators Matrix

namespace OptimalConvergenceRates.StretchedExponentialConvergence.SphereTransfer

open AverageCase.Kostlan AverageCase.UpperBounds QuarticConvergence SphereBallTransfers

variable {n D : ℕ}

theorem tangentProject_sqNorm {u v : Fin n → ℝ} (hu : ∑ i, u i ^ 2 = 1) :
    (∑ i, (tangentProject u v i) ^ 2) + (dot u v) ^ 2 = ∑ i, v i ^ 2 := by
  have huu : u ⬝ᵥ u = 1 := by simpa [dotProduct, pow_two] using hu
  simp only [pow_two]
  change (v - (u ⬝ᵥ v) • u) ⬝ᵥ (v - (u ⬝ᵥ v) • u) +
    (u ⬝ᵥ v) * (u ⬝ᵥ v) = v ⬝ᵥ v
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, huu, dotProduct_comm v u]
  ring

theorem quadratic_tangentProject_split (A : Matrix (Fin n) (Fin n) ℝ)
    (hsym : A.transpose = A) {u v : Fin n → ℝ} {lam : ℝ}
    (hu : ∑ i, u i ^ 2 = 1) (hAu : A *ᵥ u = lam • u) :
    (A *ᵥ v) ⬝ᵥ v =
      (A *ᵥ tangentProject u v) ⬝ᵥ tangentProject u v + lam * (dot u v) ^ 2 := by
  have huu : u ⬝ᵥ u = 1 := by simpa [dotProduct, pow_two] using hu
  have hcross : (A *ᵥ v) ⬝ᵥ u = lam * (u ⬝ᵥ v) := by
    rw [dotProduct_comm]
    rw [← hsym, Matrix.dotProduct_transpose_mulVec]
    rw [hAu, dotProduct_smul, smul_eq_mul, dotProduct_comm v u]
  change (A *ᵥ v) ⬝ᵥ v =
    (A *ᵥ (v - (u ⬝ᵥ v) • u)) ⬝ᵥ (v - (u ⬝ᵥ v) • u) + lam * (u ⬝ᵥ v) ^ 2
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hAu]
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, huu, hcross]
  ring

theorem form_hessian_tangentProject_split (G : Form n D) {u : Fin n → ℝ}
    (hu : u ∈ sphereLocalMinimizerSet G.toMvPolynomial) (v : Fin n → ℝ) :
    (∑ i, (∑ j, G.ambientHessian u i j * v j) * v i) =
      dot (G.tangentHessianApply u (tangentProject u v)) (tangentProject u v) +
      G.radialDerivative u * (∑ i, (tangentProject u v i) ^ 2) +
      ((D - 1 : ℕ) : ℝ) * G.radialDerivative u * (dot u v) ^ 2 := by
  classical
  have huq : ∑ i, u i ^ 2 = 1 := by simpa [sphereSet, sphereQuadratic] using hu.1
  have hgrad := ambientGradient_eq_radial_smul_of_sphereGradient_eq_zero G u
    (sphereGradient_eq_zero_of_mem_sphereLocalMinimizerSet G hu)
  let A : Matrix (Fin n) (Fin n) ℝ := fun i j ↦ G.ambientHessian u i j
  have hAu : A *ᵥ u =
      (((D - 1 : ℕ) : ℝ) * G.radialDerivative u) • u := by
    ext i
    change (∑ j, G.ambientHessian u i j * u j) = _
    rw [form_hessian_mul_radial, hgrad]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hsym : A.transpose = A := by
    ext i j
    exact congrArg (eval u) (pderiv_comm i j G.toMvPolynomial)
  have hsplit := quadratic_tangentProject_split A hsym huq hAu
    (v := v)
  have horth : dot u (tangentProject u v) = 0 :=
    dot_tangentProject_eq_zero_of_euclideanNorm_eq_one u v
      (by simp [euclideanNorm, huq])
  rw [dot_tangentHessianApply_of_tangent G u _ _ horth horth]
  have htan : (∑ i, (∑ j, (G.ambientHessian u i j -
      if i = j then G.radialDerivative u else 0) * tangentProject u v j) *
        tangentProject u v i) =
      (A *ᵥ tangentProject u v) ⬝ᵥ tangentProject u v -
        G.radialDerivative u * ∑ i, (tangentProject u v i) ^ 2 := by
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, dotProduct, Matrix.mulVec, A]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [htan]
  change _ = _ at hsplit
  dsimp [dotProduct, Matrix.mulVec, A] at hsplit ⊢
  linarith

end OptimalConvergenceRates.StretchedExponentialConvergence.SphereTransfer
