import OptimalConvergenceRates.AverageCase.UpperBounds.ScalarShift

/-!
Spectral reduction for scalar Gaussian shifts. A factor-two enlargement of the eigenvalue window
avoids endpoint bookkeeping without affecting the required linear small-radius exponent.
-/

open Matrix MeasureTheory Set Finset
open scoped BigOperators Real

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

lemma norm_toLp_eq_euclideanNorm {d : ℕ} (v : Fin d → ℝ) :
    ‖WithLp.toLp 2 v‖ = Kostlan.euclideanNorm v := by
  rw [EuclideanSpace.norm_eq, Kostlan.euclideanNorm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.norm_eq_abs, sq_abs]

/-- A diagonal map whose entries have absolute value at least `u` stretches every vector by at
least `u`. -/
lemma euclideanNorm_diag_lower {d : ℕ} (a v : Fin d → ℝ) {u : ℝ}
    (hu : 0 ≤ u) (ha : ∀ i, u ≤ |a i|) :
    u * Kostlan.euclideanNorm v ≤ Kostlan.euclideanNorm (fun i ↦ a i * v i) := by
  have hsum : u ^ 2 * ∑ i, v i ^ 2 ≤ ∑ i, (a i * v i) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hai : u ^ 2 ≤ a i ^ 2 := by
      calc
        u ^ 2 ≤ |a i| ^ 2 := (sq_le_sq₀ hu (abs_nonneg _)).mpr (ha i)
        _ = a i ^ 2 := sq_abs (a i)
    simpa [mul_pow] using mul_le_mul_of_nonneg_right hai (sq_nonneg (v i))
  rw [Kostlan.euclideanNorm, Kostlan.euclideanNorm]
  calc
    u * √(∑ i, v i ^ 2) = √(u ^ 2 * ∑ i, v i ^ 2) := by
      rw [Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq_eq_abs, abs_of_nonneg hu]
    _ ≤ √(∑ i, (a i * v i) ^ 2) := Real.sqrt_le_sqrt hsum

lemma shifted_mulVec_eigenvectorBasis {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) (c z : ℝ) (i : Fin d) :
    (M - (c * z) • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ
        ⇑(hM.eigenvectorBasis i) =
      (hM.eigenvalues i - c * z) • ⇑(hM.eigenvectorBasis i) := by
  rw [sub_mulVec, hM.mulVec_eigenvectorBasis]
  rw [smul_mulVec, one_mulVec, sub_smul]

lemma shifted_toLpLin_eigenvectorBasis {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) (c z : ℝ) (i : Fin d) :
    Matrix.toLpLin 2 2 (M - (c * z) • (1 : Matrix (Fin d) (Fin d) ℝ))
        (hM.eigenvectorBasis i) =
      (hM.eigenvalues i - c * z) • hM.eigenvectorBasis i := by
  rw [Matrix.toLpLin_apply, shifted_mulVec_eigenvectorBasis]
  rfl

/-- In the Hermitian eigenbasis, a scalar shift acts by coordinatewise multiplication with the
shifted eigenvalues. -/
lemma shifted_toLpLin_eq_repr_symm {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) (c z : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    Matrix.toLpLin 2 2 (M - (c * z) • (1 : Matrix (Fin d) (Fin d) ℝ)) v =
      hM.eigenvectorBasis.repr.symm
        (WithLp.toLp 2 fun i ↦
          (hM.eigenvalues i - c * z) * hM.eigenvectorBasis.repr v i) := by
  let b := hM.eigenvectorBasis
  let T := Matrix.toLpLin 2 2 (M - (c * z) • (1 : Matrix (Fin d) (Fin d) ℝ))
  calc
    T v = T (∑ i, b.repr v i • b i) := congrArg T (b.sum_repr v).symm
    _ = ∑ i, b.repr v i • T (b i) := by simp
    _ = ∑ i, b.repr v i • ((hM.eigenvalues i - c * z) • b i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [shifted_toLpLin_eigenvectorBasis]
    _ = ∑ i, ((hM.eigenvalues i - c * z) * b.repr v i) • b i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_smul]
      congr 1
      ring
    _ = b.repr.symm
        (WithLp.toLp 2 fun i ↦ (hM.eigenvalues i - c * z) * b.repr v i) :=
      b.sum_repr_symm (WithLp.toLp 2 fun i ↦
        (hM.eigenvalues i - c * z) * b.repr v i)

/-- If every shifted eigenvalue has absolute value at least `u`, then the shifted Hermitian matrix
stretches every vector by at least `u`. -/
lemma shifted_euclideanNorm_lower {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) (c z : ℝ)
    (v : Fin d → ℝ) {u : ℝ} (hu : 0 ≤ u)
    (ha : ∀ i, u ≤ |hM.eigenvalues i - c * z|) :
    u * Kostlan.euclideanNorm v ≤
      Kostlan.euclideanNorm
        ((M - (c * z) • (1 : Matrix (Fin d) (Fin d) ℝ)).mulVec v) := by
  let b := hM.eigenvectorBasis
  let w : Fin d → ℝ := fun i ↦ b.repr (WithLp.toLp 2 v) i
  calc
    u * Kostlan.euclideanNorm v = u * Kostlan.euclideanNorm w := by
      rw [← norm_toLp_eq_euclideanNorm, ← norm_toLp_eq_euclideanNorm]
      exact congrArg (u * ·) (b.repr.norm_map (WithLp.toLp 2 v)).symm
    _ ≤ Kostlan.euclideanNorm (fun i ↦ (hM.eigenvalues i - c * z) * w i) :=
      euclideanNorm_diag_lower _ _ hu ha
    _ = Kostlan.euclideanNorm
        ((M - (c * z) • (1 : Matrix (Fin d) (Fin d) ℝ)).mulVec v) := by
      rw [← norm_toLp_eq_euclideanNorm, ← norm_toLp_eq_euclideanNorm]
      rw [← Matrix.toLpLin_apply]
      rw [shifted_toLpLin_eq_repr_symm]
      exact (b.repr.symm.norm_map _).symm

/-- A unit vector stretched by at most `u > 0` forces an eigenvalue into the enlarged window of
radius `2u`. -/
theorem hasSmallShiftedEigenvalue_two_mul_of_smallStretch {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) (c z u : ℝ)
    (hu : 0 < u)
    (hsmall : HasSmallStretch
      (M - (c * z) • (1 : Matrix (Fin d) (Fin d) ℝ)) u) :
    HasSmallShiftedEigenvalue hM c z (2 * u) := by
  by_contra hbad
  rw [HasSmallShiftedEigenvalue] at hbad
  push Not at hbad
  obtain ⟨v, hv_unit, hv_small⟩ := hsmall
  have hlower := shifted_euclideanNorm_lower hM c z v (u := 2 * u) (by positivity)
    fun i ↦ (hbad i).le
  rw [hv_unit, mul_one] at hlower
  linarith

/-- The full unweighted scalar Gaussian shift estimate. The proof is a finite spectral union
bound, so its constant depends only on the matrix dimension and the scalar coefficient `c`. -/
theorem hasScalarShiftEstimate (d : ℕ) : HasScalarShiftEstimate d := by
  intro c hc
  refine ⟨4 * (d + 1) / c, by positivity, ?_⟩
  intro M hM u hu _hu_one
  calc
    (ProbabilityTheory.gaussianReal 0 1).real
          {z | HasSmallStretch (M - (c * z) • (1 : Matrix (Fin d) (Fin d) ℝ)) u}
        ≤ (ProbabilityTheory.gaussianReal 0 1).real
          {z | HasSmallShiftedEigenvalue hM c z (2 * u)} := by
            exact measureReal_mono
              (fun z hz ↦ hasSmallShiftedEigenvalue_two_mul_of_smallStretch hM c z u hu hz)
              (measure_ne_top _ _)
    _ ≤ d * (2 * (2 * u) / c) :=
      smallShiftedEigenvalue_probability_le hM hc (by positivity)
    _ ≤ (4 * (d + 1) / c) * u := by
      rw [show (d : ℝ) * (2 * (2 * u) / c) = (4 * d / c) * u by ring]
      apply mul_le_mul_of_nonneg_right _ hu.le
      apply div_le_div_of_nonneg_right _ hc.le
      have hd : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
      nlinarith

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
