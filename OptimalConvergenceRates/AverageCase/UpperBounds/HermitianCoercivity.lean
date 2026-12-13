import OptimalConvergenceRates.AverageCase.UpperBounds.ScalarShiftSpectral

/-!
# Hermitian coercivity from stretch

For a nonnegative Hermitian quadratic form, a lower bound on unit-vector stretch gives the
same lower bound on the quadratic form.
-/

open Matrix Finset
open scoped BigOperators Real InnerProductSpace

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

open Kostlan

lemma hermitian_dot_mulVec_eq_sum_eigenvalues {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian)
    (v : Fin d → ℝ) :
    dot v (M *ᵥ v) =
      ∑ i, hM.eigenvalues i *
        (hM.eigenvectorBasis.repr (WithLp.toLp 2 v) i) ^ 2 := by
  let b := hM.eigenvectorBasis
  let w : Fin d → ℝ := fun i ↦ b.repr (WithLp.toLp 2 v) i
  have hdiag : Matrix.toLpLin 2 2 M (WithLp.toLp 2 v) =
      b.repr.symm (WithLp.toLp 2 fun i ↦ hM.eigenvalues i * w i) := by
    simpa [b, w] using shifted_toLpLin_eq_repr_symm hM 0 0 (WithLp.toLp 2 v)
  calc
    dot v (M *ᵥ v) =
        ⟪WithLp.toLp 2 v, WithLp.toLp 2 (M *ᵥ v)⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dot, dotProduct, mul_comm]
    _ = ⟪WithLp.toLp 2 v, Matrix.toLpLin 2 2 M (WithLp.toLp 2 v)⟫_ℝ := by
      rw [Matrix.toLpLin_apply]
    _ = ⟪b.repr (WithLp.toLp 2 v),
          b.repr (Matrix.toLpLin 2 2 M (WithLp.toLp 2 v))⟫_ℝ := by
      exact (b.repr.inner_map_map _ _).symm
    _ = ⟪WithLp.toLp 2 w,
          WithLp.toLp 2 (fun i ↦ hM.eigenvalues i * w i)⟫_ℝ := by
      rw [hdiag]
      simp [b, w]
    _ = ∑ i, hM.eigenvalues i * w i ^ 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial]
      apply Finset.sum_congr rfl
      intro i _hi
      ring
    _ = ∑ i, hM.eigenvalues i *
        (hM.eigenvectorBasis.repr (WithLp.toLp 2 v) i) ^ 2 := rfl

lemma hermitian_quadratic_lower_of_eigenvalues {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian)
    {t : ℝ} (heig : ∀ i, t ≤ hM.eigenvalues i)
    (v : Fin d → ℝ) :
    t * euclideanNorm v ^ 2 ≤ dot v (M *ᵥ v) := by
  rw [hermitian_dot_mulVec_eq_sum_eigenvalues hM]
  have hnorm : euclideanNorm v =
      euclideanNorm (fun i ↦ hM.eigenvectorBasis.repr (WithLp.toLp 2 v) i) := by
    rw [← norm_toLp_eq_euclideanNorm, ← norm_toLp_eq_euclideanNorm]
    exact (hM.eigenvectorBasis.repr.norm_map (WithLp.toLp 2 v)).symm
  rw [hnorm, euclideanNorm, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _hi
  exact mul_le_mul_of_nonneg_right (heig i) (sq_nonneg _)

lemma hermitian_eigenvalues_gt_of_nonneg_of_unit_stretch {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian)
    {t : ℝ}
    (hnonneg : ∀ v : Fin d → ℝ, 0 ≤ dot v (M *ᵥ v))
    (hstretch : ∀ v : Fin d → ℝ, euclideanNorm v = 1 →
      t < euclideanNorm (M *ᵥ v)) :
    ∀ i, t < hM.eigenvalues i := by
  have hpsd : M.PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hM
    intro v
    simpa [dot, dotProduct, mul_comm] using hnonneg v
  intro i
  let b : Fin d → ℝ := ⇑(hM.eigenvectorBasis i)
  have hbunit : euclideanNorm b = 1 := by
    rw [← norm_toLp_eq_euclideanNorm]
    exact hM.eigenvectorBasis.orthonormal.1 i
  have hstretchi := hstretch b hbunit
  have heig_nonneg : 0 ≤ hM.eigenvalues i := hpsd.eigenvalues_nonneg i
  rw [hM.mulVec_eigenvectorBasis] at hstretchi
  change t < euclideanNorm (fun j ↦ hM.eigenvalues i * b j) at hstretchi
  rw [euclideanNorm_const_mul, hbunit, mul_one,
    abs_of_nonneg heig_nonneg] at hstretchi
  exact hstretchi

lemma hermitian_quadratic_lower_of_nonneg_of_unit_stretch {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian)
    {t : ℝ}
    (hnonneg : ∀ v : Fin d → ℝ, 0 ≤ dot v (M *ᵥ v))
    (hstretch : ∀ v : Fin d → ℝ, euclideanNorm v = 1 →
      t < euclideanNorm (M *ᵥ v))
    (v : Fin d → ℝ) :
    t * euclideanNorm v ^ 2 ≤ dot v (M *ᵥ v) := by
  apply hermitian_quadratic_lower_of_eigenvalues hM
  intro i
  exact (hermitian_eigenvalues_gt_of_nonneg_of_unit_stretch hM hnonneg hstretch i).le

end OptimalConvergenceRates.AverageCase.UpperBounds
