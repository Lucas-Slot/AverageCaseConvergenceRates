import OptimalConvergenceRates.AverageCase.UpperBounds.QuadraticPatches

/-!
# Continuous square root of a sphere-centered polynomial

The centered polynomial has an exact single continuous square factor on the sphere.  This
isolates why the patch construction is needed: the global square root is continuous but need
not be differentiable at its zeros.
-/

open Finset MvPolynomial Set
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open QuarticConvergence SphereBallTransfers

def centeredPolynomialRoot {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) : ℝ :=
  Real.sqrt (MvPolynomial.eval x (p - MvPolynomial.C (spherePolyMin p)))

theorem centeredPolynomialRoot_sq {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) (hx : x ∈ sphereSet n) :
    centeredPolynomialRoot p x ^ 2 =
      MvPolynomial.eval x (p - MvPolynomial.C (spherePolyMin p)) := by
  unfold centeredPolynomialRoot
  rw [Real.sq_sqrt]
  exact centerAtSphereMin_nonnegative p x hx

def centeredSphereRoot {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    C(sphereSet n, ℝ) where
  toFun x := centeredPolynomialRoot p x.1
  continuous_toFun := by
    exact Real.continuous_sqrt.comp
      ((MvPolynomial.continuous_eval
        (p - MvPolynomial.C (spherePolyMin p))).comp continuous_subtype_val)

theorem centeredSphereRoot_sq {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (x : sphereSet n) :
    (centeredSphereRoot p x) ^ 2 =
      MvPolynomial.eval x.1 (p - MvPolynomial.C (spherePolyMin p)) :=
  centeredPolynomialRoot_sq p x.1 x.2

theorem centered_hasFiniteSphereFactorization {n : ℕ}
    (p : MvPolynomial (Fin n) ℝ) :
    HasFiniteSphereFactorization
      (p - MvPolynomial.C (spherePolyMin p)) := by
  refine ⟨Fin 1, inferInstance, fun _ ↦ centeredPolynomialRoot p, ?_⟩
  intro x hx
  simp only [Fin.sum_univ_one]
  exact (centeredPolynomialRoot_sq p x hx).symm

end UpperBounds
end AverageCase
end OptimalConvergenceRates
