/-
  Critical-point and small tangent-Hessian events for the upper bound.
-/
import OptimalConvergenceRates.AverageCase.UpperBounds.RationalCharts

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan

/-- A Bombieri--Weyl unit form is good at scale `t` when it has no spherical critical point
whose tangent Hessian has a singular direction of size at most `t`. -/
def GoodAtScale {n D : ℕ} (G : Form n D) (t : ℝ) : Prop :=
  G.bwNorm = 1 ∧ ¬ SmallCriticalHessian G t

/-- The raw small-Hessian event before Bombieri--Weyl normalization. -/
def rawSmallHessianEvent (n D : ℕ) (eps : ℝ) : Set (Form n D) :=
  {G | SmallCriticalHessian G eps}

/-- The normalized bad event used in the expectation decomposition. -/
abbrev normalizedSmallHessianEvent (n D : ℕ) (t : ℝ) : Set (Form n D) :=
  normalizedBadEvent n D t

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
