import OptimalConvergenceRates.StretchedExponentialConvergence.LocalTaylorJets
import OptimalConvergenceRates.StretchedExponentialConvergence.ExteriorFactor
import OptimalConvergenceRates.AverageCase.UpperBounds.WhitenedCoordinatesJets

/-!
# All-order bounds after constant-center whitening

The inverse square-root matrices are constant in the displacement variable. Their
single inverse-curvature loss is absorbed in the derivative base, while the
zeroth-order value is bounded using the fixed spectral interval.
-/

noncomputable section

open Matrix Finset
open scoped ContDiff Topology

namespace OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant

open AverageCase.UpperBounds

variable {n : ℕ}

/-- Move one inverse scale from the amplitude into every positive derivative order. -/
theorem gevrey_rescale_amplitude {f : ℝ → ℝ} {x η C C₀ B t : ℝ}
    (hf : HasGevreyDerivBoundAt f x η (C / t) B)
    (ht : 0 < t) (htone : t ≤ 1) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hzero : |f x| ≤ C₀) :
    HasGevreyDerivBoundAt f x η (max C₀ C) (B / t) := by
  refine ⟨hf.smooth, fun k ↦ ?_⟩
  cases k with
  | zero => simpa using hzero.trans (le_max_left C₀ C)
  | succ k =>
      have hp : t ^ (k + 1) ≤ t := by
        rw [pow_succ]
        exact mul_le_of_le_one_left ht.le (pow_le_one₀ ht.le htone)
      have hi : t⁻¹ ≤ (t ^ (k + 1))⁻¹ := inv_anti₀ (pow_pos ht _) hp
      calc
        |iteratedDeriv (k + 1) f x| ≤ (C / t) * B ^ (k + 1) *
            gevreyWeight η (k + 1) := hf.bound _
        _ ≤ C * (B / t) ^ (k + 1) * gevreyWeight η (k + 1) := by
          rw [div_pow]
          simp only [div_eq_mul_inv]
          nlinarith [mul_le_mul_of_nonneg_left hi
            (mul_nonneg (mul_nonneg hC (pow_nonneg hB (k + 1)))
              (gevreyWeight_pos η (k + 1)).le)]
        _ ≤ max C₀ C * (B / t) ^ (k + 1) * gevreyWeight η (k + 1) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right C₀ C)
              (pow_nonneg (div_nonneg hB ht.le) _)) (gevreyWeight_pos η _).le

theorem spectrallyWhitenedMatrix_apply (H R : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    spectrallyWhitenedMatrix H R i j =
      ∑ k, ∑ l, (2 * inversePositiveSqrtMatrix H k i *
        inversePositiveSqrtMatrix H l j) * R k l := by
  simp only [spectrallyWhitenedMatrix, Matrix.smul_apply, Matrix.mul_apply,
    conjTranspose_apply, star_id_of_comm, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- The normalized entry amplitude is independent of the lower Hessian bound. -/
def whitenedEntryAmplitude (n : ℕ) (C : ℝ) : ℝ := max (5 / 4) (2 * (n : ℝ) ^ 2 * C)

theorem whitenedEntryAmplitude_pos (n : ℕ) (C : ℝ) :
    0 < whitenedEntryAmplitude n C :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

/-- A fixed center matrix turns the original entry bounds into normalized Gevrey bounds. -/
theorem hasGevreyDerivBoundAt_spectrallyWhitenedMatrix
    {H : Matrix (Fin n) (Fin n) ℝ} {S : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {x η C B t : ℝ} (hH : H.PosDef) (ht : 0 < t) (htone : t ≤ 1)
    (hlower : ∀ v, t * dotProduct v v ≤ dotProduct v (H.mulVec v))
    (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hentries : ∀ k l, HasGevreyDerivBoundAt (fun u ↦ S u k l) x η C B)
    (hquad : Matrix.HasQuadraticBounds (3 / 4 : ℝ) (5 / 4 : ℝ)
      (spectrallyWhitenedMatrix H (S x))) (i j : Fin n) :
    HasGevreyDerivBoundAt (fun u ↦ spectrallyWhitenedMatrix H (S u) i j) x η
      (whitenedEntryAmplitude n C) (B / t) := by
  let W := inversePositiveSqrtMatrix H
  have hcoef (k l : Fin n) : |2 * W k i * W l j| * C ≤ 2 * C / t := by
    have h := inversePositiveSqrtMatrix_entry_product_scale_le hH ht hlower k i l j
    change t * |W k i * W l j| ≤ 1 at h
    rw [le_div_iff₀ ht]
    have heq : |2 * W k i * W l j| = 2 * |W k i * W l j| := by
      rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [heq]
    nlinarith [mul_le_mul_of_nonneg_left h hC]
  have hsum := HasGevreyDerivBoundAt.finset_sum Finset.univ (fun k _ ↦
    HasGevreyDerivBoundAt.finset_sum Finset.univ (fun l _ ↦
      ((hentries k l).const_mul (2 * W k i * W l j)).mono_amplitude (hcoef k l) hB))
  have hraw : HasGevreyDerivBoundAt
      (fun u ↦ spectrallyWhitenedMatrix H (S u) i j) x η
      ((2 * (n : ℝ) ^ 2 * C) / t) B := by
    have hamp : (∑ _k : Fin n, ∑ _l : Fin n, 2 * C / t) =
        (2 * (n : ℝ) ^ 2 * C) / t := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hamp] at hsum
    simpa only [spectrallyWhitenedMatrix_apply, W] using hsum
  exact gevrey_rescale_amplitude hraw ht htone (by positivity) hB
    (hquad.abs_entry_le_hi (by norm_num) (by norm_num) i j)

theorem contDiff_spectrallyWhitenedMatrix_entry
    (H : Matrix (Fin n) (Fin n) ℝ)
    (S : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hS : ∀ i j, ContDiff ℝ ∞ (fun v ↦ S v i j)) (i j : Fin n) :
    ContDiff ℝ ∞ (fun v ↦ spectrallyWhitenedMatrix H (S v) i j) := by
  simp only [spectrallyWhitenedMatrix_apply]
  apply ContDiff.sum
  intro k _
  apply ContDiff.sum
  intro l _
  exact contDiff_const.mul (hS k l)

/-- The constant coordinate matrix used in the exact whitened quadratic identity. -/
def whiteningCoordinateMatrix (H : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := (Real.sqrt 2)⁻¹ • positiveSqrtMatrix H

theorem whiteningCoordinateMatrix_mulVec (H : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) :
    (whiteningCoordinateMatrix H).mulVec v = spectralWhitenedCoordinates H v := by
  simp only [whiteningCoordinateMatrix, smul_mulVec, spectralWhitenedCoordinates]

theorem abs_whiteningCoordinateMatrix_le {H : Matrix (Fin n) (Fin n) ℝ} {K : ℝ}
    (hH : H.PosDef) (hK : 0 ≤ K) (hdiag : ∀ i, H i i ≤ K) (i j : Fin n) :
    |whiteningCoordinateMatrix H i j| ≤ max 1 K := by
  have he := abs_positiveSqrtMatrix_entry_le_of_diagonal hH hK hdiag i j
  have hi : |(Real.sqrt 2)⁻¹| ≤ 1 := by
    rw [abs_of_pos (by positivity : 0 < (Real.sqrt 2)⁻¹)]
    exact (inv_le_one₀ (Real.sqrt_pos.mpr (by norm_num))).mpr (by norm_num)
  simp only [whiteningCoordinateMatrix, Matrix.smul_apply, smul_eq_mul, abs_mul]
  exact (mul_le_mul_of_nonneg_right hi (abs_nonneg _)).trans (by simpa using he)

/-- The actual Taylor matrix, whitened by the Hessian at its fixed center. -/
def whitenedTaylorMatrix (p : MvPolynomial (Fin n) ℝ) (z v : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  spectrallyWhitenedMatrix (hessianMatrix (periodicCosineLift p) z)
    (integratedHessianMatrix (periodicCosineLift p) z v)

theorem contDiff_whitenedTaylorMatrix_entry (p : MvPolynomial (Fin n) ℝ)
    (z : Fin n → ℝ) (i j : Fin n) :
    ContDiff ℝ ∞ (fun v ↦ whitenedTaylorMatrix p z v i j) :=
  contDiff_spectrallyWhitenedMatrix_entry _ _
    (contDiff_integratedHessianMatrix_periodicCosineLift_entry p z) i j

/-- Actual polynomial Taylor entries obey all-order normalized derivative estimates. -/
theorem hasGevreyDerivBoundAt_whitenedTaylorMatrix_update
    (p : MvPolynomial (Fin n) ℝ) {D : ℕ} (hD : p.totalDegree ≤ D)
    {U η t : ℝ} (hU : 0 ≤ U) (hη : 0 ≤ η) (ht : 0 < t) (htone : t ≤ 1)
    (hbudget : centeredCubeFourierNorm p ≤ U) (z y : Fin n → ℝ) (j : Fin n) (s : ℝ)
    (hH : (hessianMatrix (periodicCosineLift p) z).PosDef)
    (hlower : ∀ v, t * dotProduct v v ≤
      dotProduct v ((hessianMatrix (periodicCosineLift p) z).mulVec v))
    (hquad : Matrix.HasQuadraticBounds (3 / 4 : ℝ) (5 / 4 : ℝ)
      (whitenedTaylorMatrix p z (Function.update y j s))) (i k : Fin n) :
    HasGevreyDerivBoundAt
      (fun u ↦ whitenedTaylorMatrix p z (Function.update y j u) i k) s η
      (whitenedEntryAmplitude n (U * (2 * Real.pi * D) ^ 2))
      ((2 * Real.pi * D) / t) := by
  refine hasGevreyDerivBoundAt_spectrallyWhitenedMatrix
    (S := fun u ↦ integratedHessianMatrix (periodicCosineLift p) z (Function.update y j u))
    (C := U * (2 * Real.pi * D) ^ 2) (B := 2 * Real.pi * D)
    hH ht htone hlower (by positivity) (by positivity) ?_ hquad i k
  intro a b
  apply (integratedHessianMatrix_periodicCosineLift_coordinate_hasGevreyDerivBoundAt
    p hD hη hU hbudget z (Function.update y j 0) a b j s).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun u ↦ congrArg
    (fun v ↦ integratedHessianMatrix (periodicCosineLift p) z v a b)
    (update_eq_zero_add_single y j u)

end OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant
