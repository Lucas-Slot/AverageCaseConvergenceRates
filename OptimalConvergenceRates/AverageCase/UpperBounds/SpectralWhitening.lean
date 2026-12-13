import OptimalConvergenceRates.AverageCase.UpperBounds.ScalarTriangularFactor
import Mathlib.Analysis.Matrix.Order

/-!
# Constant spectral whitening

A single positive-definite center matrix is whitened by its CFC square root.  The square root
is constant in every later spatial derivative.  Exact quadratic-form transport and a relative
perturbation estimate give a fixed spectral interval for scalar Schur elimination.
-/

open Matrix Finset
open scoped BigOperators MatrixOrder

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

variable {d : ℕ}

def positiveSqrtMatrix (H : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ := CFC.sqrt H

def inversePositiveSqrtMatrix (H : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ := (positiveSqrtMatrix H)⁻¹

theorem positiveSqrtMatrix_sq {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) :
    positiveSqrtMatrix H * positiveSqrtMatrix H = H := by
  simpa [positiveSqrtMatrix, pow_two] using
    (CFC.sq_sqrt H hH.posSemidef.nonneg)

theorem positiveSqrtMatrix_isHermitian {H : Matrix (Fin d) (Fin d) ℝ} :
    (positiveSqrtMatrix H).IsHermitian := by
  exact (CFC.sqrt_nonneg H).posSemidef.isHermitian

theorem positiveSqrtMatrix_isUnit {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) : IsUnit (positiveSqrtMatrix H) := by
  exact hH.isStrictlyPositive.isUnit_cfcSqrt H

theorem positiveSqrtMatrix_mul_inverse {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) :
    positiveSqrtMatrix H * inversePositiveSqrtMatrix H = 1 := by
  apply Matrix.mul_nonsing_inv
  exact (Matrix.isUnit_iff_isUnit_det _).mp (positiveSqrtMatrix_isUnit hH)

theorem inverse_mul_positiveSqrtMatrix {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) :
    inversePositiveSqrtMatrix H * positiveSqrtMatrix H = 1 := by
  apply Matrix.nonsing_inv_mul
  exact (Matrix.isUnit_iff_isUnit_det _).mp (positiveSqrtMatrix_isUnit hH)

theorem positiveSqrtMatrix_quadratic {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) (v : Fin d → ℝ) :
    dotProduct v (H.mulVec v) =
      dotProduct ((positiveSqrtMatrix H).mulVec v)
        ((positiveSqrtMatrix H).mulVec v) := by
  let Q := positiveSqrtMatrix H
  have hQ : Q.IsHermitian := positiveSqrtMatrix_isHermitian
  have hsq : Q * Q = H := positiveSqrtMatrix_sq hH
  change dotProduct v (H.mulVec v) = dotProduct (Q.mulVec v) (Q.mulVec v)
  calc
    dotProduct v (H.mulVec v) = dotProduct v ((Q * Q).mulVec v) := by rw [hsq]
    _ = dotProduct v (Q.mulVec (Q.mulVec v)) := by rw [mulVec_mulVec]
    _ = dotProduct (Q.mulVec v) (Q.mulVec v) := by
      have hcomm := hQ.star_dotProduct_mulVec_comm v (Q.mulVec v)
      simpa only [star_trivial] using hcomm

theorem inversePositiveSqrtMatrix_quadratic_control
    {H : Matrix (Fin d) (Fin d) ℝ} {lo : ℝ}
    (hH : H.PosDef)
    (hlower : ∀ v : Fin d → ℝ,
      lo * dotProduct v v ≤ dotProduct v (H.mulVec v))
    (v : Fin d → ℝ) :
    lo * dotProduct ((inversePositiveSqrtMatrix H).mulVec v)
        ((inversePositiveSqrtMatrix H).mulVec v) ≤ dotProduct v v := by
  let Q := positiveSqrtMatrix H
  let W := inversePositiveSqrtMatrix H
  let y := W.mulVec v
  have hQW : Q * W = 1 := positiveSqrtMatrix_mul_inverse hH
  have hQy : Q.mulVec y = v := by
    dsimp [y]
    rw [mulVec_mulVec, hQW]
    simp
  have hy := hlower y
  rw [positiveSqrtMatrix_quadratic hH, hQy] at hy
  exact hy

/-- Congruence by the inverse square root, normalized to make `H / 2` the identity. -/
def spectrallyWhitenedMatrix (H : Matrix (Fin d) (Fin d) ℝ)
    (R : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (2 : ℝ) • ((inversePositiveSqrtMatrix H)ᴴ * R * inversePositiveSqrtMatrix H)

def spectralWhitenedCoordinates (H : Matrix (Fin d) (Fin d) ℝ)
    (z : Fin d → ℝ) : Fin d → ℝ :=
  (Real.sqrt 2)⁻¹ • (positiveSqrtMatrix H).mulVec z

theorem dot_spectrallyWhitenedMatrix
    (H R : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    dotProduct v ((spectrallyWhitenedMatrix H R).mulVec v) =
      2 * dotProduct ((inversePositiveSqrtMatrix H).mulVec v)
        (R.mulVec ((inversePositiveSqrtMatrix H).mulVec v)) := by
  let W := inversePositiveSqrtMatrix H
  change dotProduct v (((2 : ℝ) • (Wᴴ * R * W)).mulVec v) =
    2 * dotProduct (W.mulVec v) (R.mulVec (W.mulVec v))
  rw [smul_mulVec, dotProduct_smul]
  change 2 * dotProduct v ((Wᴴ * R * W).mulVec v) = _
  congr 1
  rw [← mulVec_mulVec v (Wᴴ * R) W]
  rw [← mulVec_mulVec (W.mulVec v) Wᴴ R]
  simpa only [conjTranspose_eq_transpose_of_trivial, dotProduct_comm] using
    (dotProduct_transpose_mulVec W v (R.mulVec (W.mulVec v)))

theorem inversePositiveSqrtMatrix_mul_whitenedCoordinates
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) (z : Fin d → ℝ) :
    (inversePositiveSqrtMatrix H).mulVec (spectralWhitenedCoordinates H z) =
      (Real.sqrt 2)⁻¹ • z := by
  let Q := positiveSqrtMatrix H
  let W := inversePositiveSqrtMatrix H
  have hWQ : W * Q = 1 := inverse_mul_positiveSqrtMatrix hH
  change W.mulVec ((Real.sqrt 2)⁻¹ • Q.mulVec z) = _
  rw [mulVec_smul, mulVec_mulVec, hWQ]
  simp

theorem spectrallyWhitenedMatrix_exact
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef)
    (R : Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℝ) :
    dotProduct (spectralWhitenedCoordinates H z)
        ((spectrallyWhitenedMatrix H R).mulVec (spectralWhitenedCoordinates H z)) =
      dotProduct z (R.mulVec z) := by
  rw [dot_spectrallyWhitenedMatrix,
    inversePositiveSqrtMatrix_mul_whitenedCoordinates hH]
  simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  have hsqrt : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrtne : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hsqrtne]
  rw [hsqrt]

theorem spectrallyWhitenedMatrix_isHermitian
    (H : Matrix (Fin d) (Fin d) ℝ) {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : R.IsHermitian) : (spectrallyWhitenedMatrix H R).IsHermitian := by
  unfold spectrallyWhitenedMatrix
  exact (isHermitian_conjTranspose_mul_mul _ hR).smul (by simp)

theorem spectrallyWhitenedMatrix_hasQuadraticBounds
    {H R : Matrix (Fin d) (Fin d) ℝ} {lo eps eta : ℝ}
    (hH : H.PosDef)
    (hlower : ∀ v : Fin d → ℝ,
      lo * dotProduct v v ≤ dotProduct v (H.mulVec v))
    (hR : R.IsHermitian)
    (hclose : ∀ v : Fin d → ℝ,
      |dotProduct v (R.mulVec v) - (1 / 2 : ℝ) * dotProduct v (H.mulVec v)| ≤
        eps * dotProduct v v)
    (heps : 0 ≤ eps) (heta : 0 ≤ eta) (hscale : 2 * eps ≤ eta * lo) :
    Matrix.HasQuadraticBounds (1 - eta) (1 + eta)
      (spectrallyWhitenedMatrix H R) := by
  refine ⟨spectrallyWhitenedMatrix_isHermitian H hR, ?_⟩
  intro v
  let Q := positiveSqrtMatrix H
  let W := inversePositiveSqrtMatrix H
  let y := W.mulVec v
  have hQW : Q * W = 1 := positiveSqrtMatrix_mul_inverse hH
  have hQy : Q.mulVec y = v := by
    dsimp [y]
    rw [mulVec_mulVec, hQW]
    simp
  have hcenter : dotProduct y (H.mulVec y) = dotProduct v v := by
    rw [positiveSqrtMatrix_quadratic hH, hQy]
  have hnorm : lo * dotProduct y y ≤ dotProduct v v := by
    simpa only [hcenter] using hlower y
  have hyy : 0 ≤ dotProduct y y := by
    simpa only [star_trivial] using dotProduct_self_star_nonneg y
  have hvv : 0 ≤ dotProduct v v := by
    simpa only [star_trivial] using dotProduct_self_star_nonneg v
  have herror :
      |2 * dotProduct y (R.mulVec y) - dotProduct v v| ≤
        2 * eps * dotProduct y y := by
    have hc := hclose y
    rw [hcenter] at hc
    have heq :
        2 * dotProduct y (R.mulVec y) - dotProduct v v =
          2 * (dotProduct y (R.mulVec y) -
            (1 / 2 : ℝ) * dotProduct v v) := by ring
    rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith
  have hscaled : 2 * eps * dotProduct y y ≤ eta * dotProduct v v := by
    calc
      2 * eps * dotProduct y y ≤ (eta * lo) * dotProduct y y := by
        exact mul_le_mul_of_nonneg_right hscale hyy
      _ = eta * (lo * dotProduct y y) := by ring
      _ ≤ eta * dotProduct v v := mul_le_mul_of_nonneg_left hnorm heta
  have herrorFinal :
      |2 * dotProduct y (R.mulVec y) - dotProduct v v| ≤
        eta * dotProduct v v := herror.trans hscaled
  rw [dot_spectrallyWhitenedMatrix]
  constructor <;>
    have habs := abs_le.mp herrorFinal <;>
    nlinarith

end OptimalConvergenceRates.AverageCase.UpperBounds
