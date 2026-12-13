import OptimalConvergenceRates.StretchedExponentialConvergence.SphereTransfer.Basic
import OptimalConvergenceRates.AverageCase.UpperBounds.SphereLocalMinima

/-! # The sphere Hessian hypothesis for the radial transfer -/

noncomputable section

open scoped BigOperators

namespace OptimalConvergenceRates.StretchedExponentialConvergence.SphereTransfer

open AverageCase.Kostlan AverageCase.UpperBounds QuarticConvergence SphereBallTransfers

/-- Every constrained local minimum on the unit sphere has tangential Hessian at least `t`.
No cardinality or separation assumption on the local minima is part of this hypothesis. -/
def SphereLocalMinHessian {n D : ℕ} (G : Form n D) (t : ℝ) : Prop :=
  ∀ u ∈ sphereLocalMinimizerSet G.toMvPolynomial, ∀ v : Fin n → ℝ,
    dot u v = 0 → t * (∑ i, v i ^ 2) ≤ dot (G.tangentHessianApply u v) v

end OptimalConvergenceRates.StretchedExponentialConvergence.SphereTransfer
