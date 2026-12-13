import OptimalConvergenceRates.AverageCase.UpperBounds.IteratedKernelLinearity

/-!
# Comparing continuous-map and pointwise kernel iteration

The linear-map packaging of the normalized sphere kernel has the same pointwise Boolean
iterates as the original function-level operator used by the polynomial realization.
-/

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open QuarticConvergence SphereBallTransfers

/-- Evaluation of the continuous-map Boolean iterate agrees with the original pointwise
Boolean iterate. -/
theorem booleanIterate_sphereKernelContinuousLinearMap_apply {n : ℕ} (hn : 0 < n)
    (p k : ℕ) (base : sphereSet n) (m : ℕ) (f : C(sphereSet n, ℝ))
    (x : sphereSet n) :
    booleanIterate (sphereKernelContinuousLinearMap hn p k base) m f x =
      booleanIterate (normalizedSphereKernelOperator p k base) m f x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
      rw [booleanIterate_succ, booleanIterate_succ]
      change booleanIterate (sphereKernelContinuousLinearMap hn p k base) m f x +
          normalizedSphereKernelOperator p k base
            (f - booleanIterate (sphereKernelContinuousLinearMap hn p k base) m f) x =
        booleanIterate (normalizedSphereKernelOperator p k base) m f x +
          normalizedSphereKernelOperator p k base
            (f - booleanIterate (normalizedSphereKernelOperator p k base) m f) x
      rw [ih]
      congr 2
      funext y
      exact congrArg (fun z ↦ f y - z) (ih y)

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
