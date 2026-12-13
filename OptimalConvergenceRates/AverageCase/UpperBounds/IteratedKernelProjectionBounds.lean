import OptimalConvergenceRates.AverageCase.UpperBounds.IteratedKernelApply

/-!
# Uniform scalar-projection bounds for Boolean residuals

This small adapter lets a bound quantified over every point feed the pointwise Euclidean
scalarization theorem without expanding a fixed finite Boolean iterate during elaboration.
-/

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open QuarticConvergence

/-- A uniform scalar residual estimate gives the corresponding pointwise Euclidean residual
estimate for every member of the finite family. -/
theorem norm_booleanResidual_continuousFamily_le_uniform
    {X : Type} [TopologicalSpace X] {N : ℕ}
    (K : C(X, ℝ) →ₗ[ℝ] C(X, ℝ)) (m : ℕ) (g : Fin N → C(X, ℝ))
    {delta : ℝ}
    (hprojection : ∀ a : EuclideanSpace ℝ (Fin N), ‖a‖ ≤ 1 →
      ∀ x : X,
        |(projectContinuousFamily a g -
          booleanIterate K m (projectContinuousFamily a g)) x| ≤ delta)
    (x : X) :
    ‖finiteEuclideanVector
        (fun j x ↦ (g j - booleanIterate K m (g j)) x) x‖ ≤ delta :=
  norm_booleanResidual_continuousFamily_le K m g x
    (fun a ha ↦ hprojection a ha x)

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
