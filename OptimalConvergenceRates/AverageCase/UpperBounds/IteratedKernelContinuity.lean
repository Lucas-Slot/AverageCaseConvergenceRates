import OptimalConvergenceRates.AverageCase.UpperBounds.IteratedKernelPolynomial
import OptimalConvergenceRates.QuarticConvergence.Sphere.Analysis.FiniteAtomFilter

/-!
# Continuity and coefficient integrability of iterated kernel filters

For a continuous sphere function, every residual occurring in finite Boolean iteration is
continuous. Consequently all coefficient integrals used by the ambient polynomial
representative exist automatically.
-/

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open QuarticConvergence SphereBallTransfers

/-- A continuous input automatically satisfies every coefficient-integrability condition
needed through a finite Boolean iteration. -/
theorem iteratedKernelCoeffIntegrable_of_continuous {n : ℕ} (hn : 0 < n)
    (p k : ℕ) (base : sphereSet n) (m : ℕ) (v : sphereSet n → ℝ)
    (hv : Continuous v) : IteratedKernelCoeffIntegrable p k base m v := by
  induction m with
  | zero => trivial
  | succ m ih =>
      refine ⟨ih, ?_⟩
      apply zonalKernelCoeffIntegrable_of_continuous hn p k _
      · exact hv.sub <|
          (MvPolynomial.continuous_eval
            (iteratedKernelPolynomial p k base m v)).comp continuous_subtype_val
      · exact zonalKernelCoeffContinuous p k

/-- For continuous input, the iterated polynomial evaluates to the abstract Boolean iterate
without any additional coefficient-integrability hypothesis. -/
theorem eval_iteratedKernelPolynomial_of_continuous {n : ℕ} (hn : 0 < n)
    (p k : ℕ) (base : sphereSet n) (m : ℕ) (v : sphereSet n → ℝ)
    (hv : Continuous v) (x : sphereSet n) :
    MvPolynomial.eval x.1 (iteratedKernelPolynomial p k base m v) =
      booleanIterate (normalizedSphereKernelOperator p k base) m v x :=
  eval_iteratedKernelPolynomial p k base m v
    (iteratedKernelCoeffIntegrable_of_continuous hn p k base m v hv) x

/-- Every finite Boolean iterate of the normalized kernel is continuous. -/
theorem continuous_booleanIterate_normalizedSphereKernelOperator {n : ℕ} (hn : 0 < n)
    (p k : ℕ) (base : sphereSet n) (m : ℕ) (v : sphereSet n → ℝ)
    (hv : Continuous v) :
    Continuous (booleanIterate (normalizedSphereKernelOperator p k base) m v) := by
  have heq : booleanIterate (normalizedSphereKernelOperator p k base) m v =
      fun x : sphereSet n ↦
        MvPolynomial.eval x.1 (iteratedKernelPolynomial p k base m v) := by
    funext x
    exact (eval_iteratedKernelPolynomial_of_continuous hn p k base m v hv x).symm
  rw [heq]
  exact (MvPolynomial.continuous_eval _).comp continuous_subtype_val

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
