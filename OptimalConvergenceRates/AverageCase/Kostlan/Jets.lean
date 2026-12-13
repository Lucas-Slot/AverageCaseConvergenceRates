/-
  OptimalConvergenceRates/AverageCase/Kostlan/Jets.lean

  Ambient and spherical first- and second-jet definitions for homogeneous forms.
-/
import OptimalConvergenceRates.AverageCase.Kostlan.Evaluation

open MvPolynomial Finset
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace Kostlan

/-- Euclidean dot product, stated on function coordinates to match `MvPolynomial.eval`. -/
def dot {n : ℕ} (x y : Fin n → ℝ) : ℝ := ∑ i, x i * y i

/-- Euclidean norm, stated on function coordinates. -/
def euclideanNorm {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ i, x i ^ 2)

/-- Orthogonal projection onto the hyperplane perpendicular to `x` when `x` is a unit vector. -/
def tangentProject {n : ℕ} (x y : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ y i - dot x y * x i

/-- Ambient gradient obtained by evaluating formal partial derivatives. -/
def Form.ambientGradient {n D : ℕ} (G : Form n D) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ MvPolynomial.eval x (pderiv i G.toMvPolynomial)

/-- Ambient Hessian obtained by evaluating iterated formal partial derivatives. -/
def Form.ambientHessian {n D : ℕ} (G : Form n D) (x : Fin n → ℝ) :
    Fin n → Fin n → ℝ :=
  fun i j ↦ MvPolynomial.eval x (pderiv j (pderiv i G.toMvPolynomial))

/-- The ambient gradient projected onto the tangent hyperplane at `x`. -/
def Form.sphereGradient {n D : ℕ} (G : Form n D) (x : Fin n → ℝ) : Fin n → ℝ :=
  tangentProject x (G.ambientGradient x)

/-- The radial derivative appearing in the tangent-Hessian formula. -/
def Form.radialDerivative {n D : ℕ} (G : Form n D) (x : Fin n → ℝ) : ℝ :=
  dot x (G.ambientGradient x)

/-- Apply the intrinsic sphere Hessian in ambient coordinates and project the output back to
the tangent hyperplane. The input is projected as well, making the definition total. -/
def Form.tangentHessianApply {n D : ℕ} (G : Form n D)
    (x v : Fin n → ℝ) : Fin n → ℝ :=
  let w := tangentProject x v
  tangentProject x fun i ↦
    ∑ j, (G.ambientHessian x i j - if i = j then G.radialDerivative x else 0) * w j

/-- A form has a spherical critical point with tangent-Hessian singular value at most `eps`.
The witnesses are ambient unit vectors, with `v` tangent to `x`; no critical point or
eigenvector is selected globally. -/
def SmallCriticalHessian {n D : ℕ} (G : Form n D) (eps : ℝ) : Prop :=
  ∃ x v : Fin n → ℝ,
    euclideanNorm x = 1 ∧ euclideanNorm v = 1 ∧ dot x v = 0 ∧
      G.sphereGradient x = 0 ∧ euclideanNorm (G.tangentHessianApply x v) ≤ eps

/-- The bad event for normalized coefficients, using the zero convention built into
`Form.bwNormalize`. -/
def normalizedBadEvent (n D : ℕ) (eps : ℝ) : Set (Form n D) :=
  {G | G.bwNorm = 0 ∨ SmallCriticalHessian G.bwNormalize eps}

end Kostlan
end AverageCase
end OptimalConvergenceRates

end
