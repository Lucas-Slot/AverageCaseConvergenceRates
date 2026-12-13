import OptimalConvergenceRates.AverageCase.Kostlan.EvaluationKernel

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Orthogonal invariance of the finite Kostlan coefficient model

Evaluation vectors span the coefficient space and their Gram kernel is invariant under an
ambient orthogonal change of variables. We use a basis selected from those evaluation vectors
to construct the corresponding coefficient-space isometry.
-/

open Finset MeasureTheory Set Module
open scoped BigOperators InnerProductSpace

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace Kostlan

/-- The basis index selected from the spanning set of evaluation vectors. -/
abbrev EvaluationBasisIndex (n D : ℕ) :=
  (linearIndepOn_empty ℝ
      (id : StandardCoeff n D → StandardCoeff n D)).extend
    (Set.empty_subset (Set.range (evaluationVector n D)))

theorem top_le_span_evaluationVector (n D : ℕ) :
    ⊤ ≤ Submodule.span ℝ (Set.range (evaluationVector n D)) := by
  rw [span_range_evaluationVector_eq_top]

/-- A coefficient basis whose vectors are actual evaluation representers. -/
def evaluationBasis (n D : ℕ) :
    Basis (EvaluationBasisIndex n D) ℝ (StandardCoeff n D) :=
  Module.Basis.ofSpan (top_le_span_evaluationVector n D)

/-- A point representing a selected evaluation-basis vector. -/
def evaluationBasisPoint (n D : ℕ) (i : EvaluationBasisIndex n D) : Fin n → ℝ :=
  Classical.choose <| show evaluationBasis n D i ∈ Set.range (evaluationVector n D) from
    Module.Basis.ofSpan_subset (top_le_span_evaluationVector n D) (Set.mem_range_self i)

@[simp]
theorem evaluationBasis_eq_evaluationVector (n D : ℕ) (i : EvaluationBasisIndex n D) :
    evaluationBasis n D i = evaluationVector n D (evaluationBasisPoint n D i) :=
  (Classical.choose_spec <| show evaluationBasis n D i ∈ Set.range (evaluationVector n D) from
    Module.Basis.ofSpan_subset (top_le_span_evaluationVector n D) (Set.mem_range_self i)).symm

/-- Apply an ambient orthogonal map to an ordinary coordinate vector. -/
def orthogonalPoint {n : ℕ} (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
    EuclideanSpace ℝ (Fin n)) (x : Fin n → ℝ) : Fin n → ℝ :=
  Q (WithLp.toLp 2 x)

theorem dot_orthogonalPoint {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (x y : Fin n → ℝ) :
    dot (orthogonalPoint Q x) (orthogonalPoint Q y) = dot x y := by
  have h := Q.inner_map_map (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  rw [PiLp.inner_apply, PiLp.inner_apply] at h
  simpa [orthogonalPoint, dot, RCLike.inner_apply, conj_trivial, mul_comm] using h

/-- The coefficient-linear map obtained by rotating every selected evaluation basis point. -/
def coefficientRotationLinearMap {n D : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    StandardCoeff n D →ₗ[ℝ] StandardCoeff n D :=
  (evaluationBasis n D).constr ℝ fun i ↦
    evaluationVector n D (orthogonalPoint Q (evaluationBasisPoint n D i))

@[simp]
theorem coefficientRotationLinearMap_basis {n D : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (i : EvaluationBasisIndex n D) :
    coefficientRotationLinearMap Q (evaluationBasis n D i) =
      evaluationVector n D (orthogonalPoint Q (evaluationBasisPoint n D i)) := by
  exact (evaluationBasis n D).constr_basis ℝ _ i

theorem coefficientRotationLinearMap_inner_basis {n D : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (i j : EvaluationBasisIndex n D) :
    ⟪coefficientRotationLinearMap Q (evaluationBasis n D i),
        coefficientRotationLinearMap Q (evaluationBasis n D j)⟫_ℝ =
      ⟪evaluationBasis n D i, evaluationBasis n D j⟫_ℝ := by
  rw [coefficientRotationLinearMap_basis, coefficientRotationLinearMap_basis]
  rw [evaluationBasis_eq_evaluationVector, evaluationBasis_eq_evaluationVector]
  simp only [inner_evaluationVector]
  rw [dot_orthogonalPoint]

@[simp]
theorem coefficientRotationLinearMap_inner_selectedEvaluation {n D : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (i j : EvaluationBasisIndex n D) :
    ⟪coefficientRotationLinearMap Q
        (evaluationVector n D (evaluationBasisPoint n D i)),
      coefficientRotationLinearMap Q
        (evaluationVector n D (evaluationBasisPoint n D j))⟫_ℝ =
      ⟪evaluationVector n D (evaluationBasisPoint n D i),
        evaluationVector n D (evaluationBasisPoint n D j)⟫_ℝ := by
  rw [← evaluationBasis_eq_evaluationVector, ← evaluationBasis_eq_evaluationVector]
  exact coefficientRotationLinearMap_inner_basis Q i j

/-- The rotation map preserves the full coefficient inner product. -/
theorem coefficientRotationLinearMap_inner {n D : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (x y : StandardCoeff n D) :
    ⟪coefficientRotationLinearMap Q x, coefficientRotationLinearMap Q y⟫_ℝ =
      ⟪x, y⟫_ℝ := by
  classical
  let b := evaluationBasis n D
  rw [← b.linearCombination_repr x, ← b.linearCombination_repr y,
    Finsupp.apply_linearCombination, Finsupp.apply_linearCombination]
  simp only [Finsupp.linearCombination_apply]
  dsimp [b]
  simp [Finsupp.sum_inner, Finsupp.inner_sum, inner_smul_left, inner_smul_right,
    coefficientRotationLinearMap_inner_selectedEvaluation]

/-- Ambient orthogonal changes induce a genuine Euclidean equivalence of Kostlan
coefficient space. -/
def coefficientRotation {n D : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    StandardCoeff n D ≃ₗᵢ[ℝ] StandardCoeff n D :=
  LinearIsometryEquiv.ofSurjective
    ((coefficientRotationLinearMap Q).isometryOfInner
      (coefficientRotationLinearMap_inner Q))
    (LinearMap.surjective_of_injective
      ((coefficientRotationLinearMap Q).isometryOfInner
        (coefficientRotationLinearMap_inner Q)).injective)

@[simp]
theorem coefficientRotation_toLinearMap {n D : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    (coefficientRotation (D := D) Q).toLinearMap =
      coefficientRotationLinearMap (D := D) Q := rfl

/-- The coefficient rotation sends every evaluation representer to the representer at the
rotated ambient point. -/
theorem coefficientRotation_evaluationVector {n D : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (x : Fin n → ℝ) :
    coefficientRotation (D := D) Q (evaluationVector n D x) =
      evaluationVector n D (orthogonalPoint Q x) := by
  let b := (evaluationBasis n D).map
    (coefficientRotation (D := D) Q).toLinearEquiv
  apply InnerProductSpace.ext_inner_right_basis b
  intro i
  change ⟪coefficientRotation (D := D) Q (evaluationVector n D x),
      coefficientRotation (D := D) Q (evaluationBasis n D i)⟫_ℝ =
    ⟪evaluationVector n D (orthogonalPoint Q x),
      coefficientRotation (D := D) Q (evaluationBasis n D i)⟫_ℝ
  rw [LinearIsometryEquiv.inner_map_map]
  rw [evaluationBasis_eq_evaluationVector]
  change ⟪evaluationVector n D x, evaluationVector n D (evaluationBasisPoint n D i)⟫_ℝ =
    ⟪evaluationVector n D (orthogonalPoint Q x),
      coefficientRotation (D := D) Q
        (evaluationVector n D (evaluationBasisPoint n D i))⟫_ℝ
  rw [show coefficientRotation (D := D) Q
      (evaluationVector n D (evaluationBasisPoint n D i)) =
        coefficientRotationLinearMap (D := D) Q
          (evaluationVector n D (evaluationBasisPoint n D i)) by rfl]
  have hmap : coefficientRotationLinearMap (D := D) Q
      (evaluationVector n D (evaluationBasisPoint n D i)) =
        evaluationVector n D
          (orthogonalPoint Q (evaluationBasisPoint n D i)) := by
    rw [← evaluationBasis_eq_evaluationVector]
    exact coefficientRotationLinearMap_basis Q i
  rw [hmap]
  simp only [inner_evaluationVector]
  rw [dot_orthogonalPoint]

/-- Standard Gaussian coefficients are invariant under every ambient orthogonal change. -/
theorem map_coefficientRotation_standardLaw {n D : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    (standardLaw n D).map (coefficientRotation (D := D) Q) = standardLaw n D := by
  exact ProbabilityTheory.stdGaussian_map (coefficientRotation (D := D) Q)

/-- Evaluation covariance under simultaneous coefficient and ambient rotation. -/
theorem evalStandard_coefficientRotation_orthogonalPoint {n D : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (z : StandardCoeff n D) (x : Fin n → ℝ) :
    evalStandard (coefficientRotation (D := D) Q z) (orthogonalPoint Q x) =
      evalStandard z x := by
  rw [← inner_evaluationVector_right, ← inner_evaluationVector_right]
  rw [← coefficientRotation_evaluationVector]
  exact LinearIsometryEquiv.inner_map_map _ _ _

@[simp]
theorem orthogonalPoint_symm_apply {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (x : Fin n → ℝ) :
    orthogonalPoint Q (orthogonalPoint Q.symm x) = x := by
  ext i
  exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i)
    (Q.apply_symm_apply (WithLp.toLp 2 x))

/-- A coefficient rotation acts on the represented polynomial by precomposition with the
inverse ambient rotation. -/
theorem evalStandard_coefficientRotation {n D : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (z : StandardCoeff n D) (x : Fin n → ℝ) :
    evalStandard (coefficientRotation (D := D) Q z) x =
      evalStandard z (orthogonalPoint Q.symm x) := by
  conv_lhs => rw [← orthogonalPoint_symm_apply Q x]
  exact evalStandard_coefficientRotation_orthogonalPoint Q z (orthogonalPoint Q.symm x)

end Kostlan
end AverageCase
end OptimalConvergenceRates

end
