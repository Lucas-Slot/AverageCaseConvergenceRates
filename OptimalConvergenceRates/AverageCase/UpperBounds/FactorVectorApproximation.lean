import OptimalConvergenceRates.AverageCase.UpperBounds.FactorVector
import OptimalConvergenceRates.QuarticConvergence.Sphere.Analysis.FiniteErrorAssembly

/-!
# Dimension-free assembly of filtered factors

The Euclidean error of a finite vector of factor approximations controls the error of the sum
of their squares with a constant independent of the number of factors.
-/

open MvPolynomial Finset
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open QuarticConvergence SphereBallTransfers

/-- The ambient polynomial obtained by summing the squares of a finite polynomial vector. -/
def sumSquaresPolynomial {n N : ℕ} (q : Fin N → MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ :=
  ∑ j, (q j) ^ 2

/-- Uniform degree control on the factor polynomials gives an ordinary degree-bounded SOS. -/
def degreeBoundedSOS_sumSquaresPolynomial {n N r : ℕ}
    (q : Fin N → MvPolynomial (Fin n) ℝ) (hq : ∀ j, (q j).totalDegree ≤ r) :
    DegreeBoundedSOS (sumSquaresPolynomial q) r := by
  exact DegreeBoundedSOS.ofFinSquares q hq

/-- Pointwise evaluation of a finite polynomial sum of squares is the squared Euclidean norm
of its evaluation vector. -/
theorem eval_sumSquaresPolynomial {n N : ℕ}
    (q : Fin N → MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    MvPolynomial.eval x (sumSquaresPolynomial q) =
      ‖WithLp.toLp 2 (fun j ↦ MvPolynomial.eval x (q j))‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [sumSquaresPolynomial]

/-- A pointwise Euclidean factor error gives the dimension-free quadratic error estimate. -/
theorem abs_eval_sub_sumSquaresPolynomial_le {n N : ℕ}
    (F : MvPolynomial (Fin n) ℝ) (g : Fin N → (Fin n → ℝ) → ℝ)
    (q : Fin N → MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ)
    {M delta : ℝ} (_hM : 0 ≤ M) (hdelta : 0 ≤ delta)
    (hfactor : MvPolynomial.eval x F = ∑ j, (g j x) ^ 2)
    (hgnorm : ‖WithLp.toLp 2 (fun j ↦ g j x)‖ ≤ M)
    (herror :
      ‖WithLp.toLp 2 (fun j ↦ g j x - MvPolynomial.eval x (q j))‖ ≤ delta) :
    |MvPolynomial.eval x (F - sumSquaresPolynomial q)| ≤ delta * (2 * M + delta) := by
  let gv : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun j ↦ g j x
  let qv : EuclideanSpace ℝ (Fin N) :=
    WithLp.toLp 2 fun j ↦ MvPolynomial.eval x (q j)
  have hdiff_eq : gv - qv =
      WithLp.toLp 2 (fun j ↦ g j x - MvPolynomial.eval x (q j)) := by
    ext j
    rfl
  have hdiff : ‖gv - qv‖ ≤ delta := by
    rw [hdiff_eq]
    exact herror
  have hqnorm : ‖qv‖ ≤ M + delta := by
    calc
      ‖qv‖ = ‖gv - (gv - qv)‖ := by congr 1; abel
      _ ≤ ‖gv‖ + ‖gv - qv‖ := norm_sub_le _ _
      _ ≤ M + delta := add_le_add hgnorm hdiff
  have hsum : ‖gv‖ + ‖qv‖ ≤ 2 * M + delta := by linarith
  have hgvSq : ‖gv‖ ^ 2 = ∑ j, (g j x) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
  have hqvSq : ‖qv‖ ^ 2 = ∑ j, (MvPolynomial.eval x (q j)) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
  calc
    |MvPolynomial.eval x (F - sumSquaresPolynomial q)| =
        |‖gv‖ ^ 2 - ‖qv‖ ^ 2| := by
      rw [map_sub, eval_sumSquaresPolynomial, hfactor, ← hgvSq]
    _ ≤ ‖gv - qv‖ * (‖gv‖ + ‖qv‖) := abs_sq_norm_sub_sq_norm_le gv qv
    _ ≤ delta * (2 * M + delta) :=
      mul_le_mul hdiff hsum (by positivity) hdelta

/-- Uniform factor-vector approximation controls the sphere sup norm with no dependence on the
number of factors. -/
theorem sphereSupNorm_sub_sumSquaresPolynomial_le {n N : ℕ} (hn : 0 < n)
    (F : MvPolynomial (Fin n) ℝ) (g : Fin N → (Fin n → ℝ) → ℝ)
    (q : Fin N → MvPolynomial (Fin n) ℝ) {M delta : ℝ}
    (hM : 0 ≤ M) (hdelta : 0 ≤ delta)
    (hfactor : ∀ x, x ∈ sphereSet n → MvPolynomial.eval x F = ∑ j, (g j x) ^ 2)
    (hgnorm : ∀ x, x ∈ sphereSet n → ‖WithLp.toLp 2 (fun j ↦ g j x)‖ ≤ M)
    (herror : ∀ x, x ∈ sphereSet n →
      ‖WithLp.toLp 2 (fun j ↦ g j x - MvPolynomial.eval x (q j))‖ ≤ delta) :
    sphereSupNorm (F - sumSquaresPolynomial q) ≤ delta * (2 * M + delta) := by
  apply sphereSupNorm_le_of_bound hn
  intro x hx
  exact abs_eval_sub_sumSquaresPolynomial_le F g q x hM hdelta
    (hfactor x hx) (hgnorm x hx) (herror x hx)

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
