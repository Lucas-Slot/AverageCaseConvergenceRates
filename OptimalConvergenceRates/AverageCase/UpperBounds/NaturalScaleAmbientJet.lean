import OptimalConvergenceRates.AverageCase.UpperBounds.AmbientJetRotationVector
import Mathlib.Algebra.Order.Chebyshev

/-!
# Natural-scale ambient derivative bounds

This module converts the pointwise, order-by-order squared derivative estimates produced by the
patch construction into the truncated ambient-jet estimate used by the rotation-word adapter.
The truncation order is essential: an order-`r` rotation word uses only derivatives through
order `r`.
-/

open Finset MvPolynomial Set
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan QuarticConvergence SphereBallTransfers

section VectorValued

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Natural squared derivative estimates, retaining the derivative-order-dependent power of
the Hessian scale. -/
def HasNaturalScaleAmbientDerivativeBound {n : ℕ} (q : ℕ) (t A : ℝ)
    (f : (Fin n → ℝ) → V) : Prop :=
  ContDiff ℝ q f ∧ 0 ≤ A ∧ 0 < t ∧ t ≤ 1 ∧
    ∀ j : ℕ, j ≤ q → ∀ x : sphereSet n,
      t ^ (3 * j) * ‖iteratedFDeriv ℝ j f x.1‖ ^ 2 ≤ A ^ 2

/-- Per-order derivative estimates control the jet truncated at the same order. -/
theorem ambientVectorJetNorm_naturalScale_sq_le {n q r : ℕ}
    {t A : ℝ} {f : (Fin n → ℝ) → V}
    (ht : 0 < t) (htone : t ≤ 1)
    (hderiv : ∀ j : ℕ, j ≤ q → ∀ x : sphereSet n,
      t ^ (3 * j) * ‖iteratedFDeriv ℝ j f x.1‖ ^ 2 ≤ A ^ 2)
    (hr : r ≤ q) (x : sphereSet n) :
    t ^ (3 * r) * (ambientVectorJetNorm r f x.1) ^ 2 ≤
      (((r : ℝ) + 1) * A) ^ 2 := by
  have hsum := sq_sum_le_card_mul_sum_sq
    (s := Finset.range (r + 1))
    (f := fun j ↦ ‖iteratedFDeriv ℝ j f x.1‖)
  have hterm : ∀ j ∈ Finset.range (r + 1),
      t ^ (3 * r) * ‖iteratedFDeriv ℝ j f x.1‖ ^ 2 ≤ A ^ 2 := by
    intro j hj
    have hjr : j ≤ r := by
      simp only [Finset.mem_range] at hj
      omega
    have hpow : t ^ (3 * r) ≤ t ^ (3 * j) :=
      pow_le_pow_of_le_one ht.le htone (by omega)
    exact (mul_le_mul_of_nonneg_right hpow (sq_nonneg _)).trans
      (hderiv j (hjr.trans hr) x)
  unfold ambientVectorJetNorm
  calc
    t ^ (3 * r) * (∑ j ∈ Finset.range (r + 1),
        ‖iteratedFDeriv ℝ j f x.1‖) ^ 2 ≤
        t ^ (3 * r) * ((r + 1 : ℕ) * ∑ j ∈ Finset.range (r + 1),
          ‖iteratedFDeriv ℝ j f x.1‖ ^ 2) := by
      gcongr
      simpa using hsum
    _ = ((r : ℝ) + 1) * ∑ j ∈ Finset.range (r + 1),
          (t ^ (3 * r) * ‖iteratedFDeriv ℝ j f x.1‖ ^ 2) := by
      simp_rw [Finset.mul_sum]
      push_cast
      ring_nf
    _ ≤ ((r : ℝ) + 1) * ∑ _j ∈ Finset.range (r + 1), A ^ 2 := by
      gcongr with j hj
      exact hterm j hj
    _ = (((r : ℝ) + 1) * A) ^ 2 := by
      simp
      ring

/-- Finite constant absorbing the ambient-to-rotation comparison at all orders through `q`. -/
def ambientJetScaleConstant (n q : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (q + 1),
    sphereRotationAmbientBase n r ^ r * ((r : ℝ) + 1)

theorem ambientJetScaleTerm_nonneg (n r : ℕ) :
    0 ≤ sphereRotationAmbientBase n r ^ r * ((r : ℝ) + 1) := by
  exact mul_nonneg (pow_nonneg (sphereRotationAmbientBase_nonneg n r) r) (by positivity)

theorem ambientJetScaleTerm_le {n q r : ℕ} (hr : r ≤ q) :
    sphereRotationAmbientBase n r ^ r * ((r : ℝ) + 1) ≤
      ambientJetScaleConstant n q := by
  unfold ambientJetScaleConstant
  exact Finset.single_le_sum
    (s := Finset.range (q + 1))
    (f := fun i ↦ sphereRotationAmbientBase n i ^ i * ((i : ℝ) + 1))
    (fun i _hi ↦ ambientJetScaleTerm_nonneg n i) (by simp; omega)

theorem ambientJetScaleConstant_pos (n q : ℕ) :
    0 < ambientJetScaleConstant n q := by
  have h := ambientJetScaleTerm_le (n := n) (q := q) (r := 0) (by omega)
  simp [sphereRotationAmbientBase] at h
  linarith

/-- The natural pointwise derivative contract implies the ambient-jet contract needed for all
rotation words, with one finite constant chosen before the objective and scale. -/
theorem HasNaturalScaleAmbientDerivativeBound.jetEstimate {n q : ℕ}
    {t A : ℝ} {f : (Fin n → ℝ) → V}
    (h : HasNaturalScaleAmbientDerivativeBound q t A f)
    (r : ℕ) (hr : r ≤ q) (x : sphereSet n) :
    t ^ (3 * r) *
        (sphereRotationAmbientBase n r ^ r *
          ambientVectorJetNorm r f x.1) ^ 2 ≤
      (ambientJetScaleConstant n q * A) ^ 2 := by
  have hjet := ambientVectorJetNorm_naturalScale_sq_le
    h.2.2.1 h.2.2.2.1 h.2.2.2.2 hr x
  have hbase : 0 ≤ sphereRotationAmbientBase n r ^ r :=
    pow_nonneg (sphereRotationAmbientBase_nonneg n r) r
  have hfactor :
      sphereRotationAmbientBase n r ^ r * ((r : ℝ) + 1) ≤
        ambientJetScaleConstant n q := ambientJetScaleTerm_le hr
  calc
    t ^ (3 * r) *
        (sphereRotationAmbientBase n r ^ r * ambientVectorJetNorm r f x.1) ^ 2 =
        (sphereRotationAmbientBase n r ^ r) ^ 2 *
          (t ^ (3 * r) * (ambientVectorJetNorm r f x.1) ^ 2) := by ring
    _ ≤ (sphereRotationAmbientBase n r ^ r) ^ 2 *
          (((r : ℝ) + 1) * A) ^ 2 := by
      exact mul_le_mul_of_nonneg_left hjet (sq_nonneg _)
    _ = (sphereRotationAmbientBase n r ^ r * ((r : ℝ) + 1) * A) ^ 2 := by ring
    _ ≤ (ambientJetScaleConstant n q * A) ^ 2 := by
      apply (sq_le_sq₀
        (mul_nonneg (mul_nonneg hbase (by positivity)) h.2.1)
        (mul_nonneg (ambientJetScaleConstant_pos n q).le h.2.1)).2
      exact mul_le_mul_of_nonneg_right hfactor h.2.1

end VectorValued

end UpperBounds
end AverageCase
end OptimalConvergenceRates
