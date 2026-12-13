/-
  OptimalConvergenceRates/AverageCase/Kostlan/Law.lean

  The degree- and dimension-generic Kostlan product law in ordinary monomial coordinates.
-/
import Mathlib.Probability.Distributions.Gaussian.Real
import OptimalConvergenceRates.AverageCase.Kostlan.Basic

open Finset MeasureTheory
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace Kostlan

/-- The variance `D! / a!` of the ordinary monomial coefficient indexed by `a`. -/
def variance {n D : ℕ} (a : MonomialIndex n D) : NNReal :=
  (Nat.factorial D : NNReal) / ∏ i, (Nat.factorial (a.1 i).val : NNReal)

theorem variance_pos {n D : ℕ} (a : MonomialIndex n D) : 0 < variance a := by
  unfold variance
  positivity

theorem variance_ne_zero {n D : ℕ} (a : MonomialIndex n D) : variance a ≠ 0 :=
  ne_of_gt (variance_pos a)

/-- The Kostlan law on degree-`D` forms in `n` variables. In ordinary monomial coordinates,
the coefficients are independent centered Gaussians with variances `D! / a!`. -/
def law (n D : ℕ) : Measure (Form n D) :=
  Measure.pi fun a ↦ ProbabilityTheory.gaussianReal 0 (variance a)

instance instIsProbabilityMeasureLaw (n D : ℕ) : IsProbabilityMeasure (law n D) := by
  unfold law
  infer_instance

end Kostlan
end AverageCase
end OptimalConvergenceRates

end
