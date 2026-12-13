/-
  OptimalConvergenceRates/AverageCase/Kostlan/LawEquivalence.lean

  Equivalence of the Euclidean standard-Gaussian and independent ordinary-coordinate models.
-/
import OptimalConvergenceRates.AverageCase.Kostlan.StandardCoordinates

open MeasureTheory

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace Kostlan

/-- Pushing the Euclidean standard Gaussian through the coefficient rescaling gives exactly
the independent ordinary-coordinate Kostlan product law. -/
theorem lawFromStandard_eq_law (n D : ℕ) : lawFromStandard n D = law n D := by
  classical
  unfold lawFromStandard standardLaw law
  rw [← ProbabilityTheory.map_pi_eq_stdGaussian]
  rw [Measure.map_map]
  · change (Measure.pi (fun _ : MonomialIndex n D ↦
        ProbabilityTheory.gaussianReal 0 1)).map
      (fun x a ↦ Real.sqrt (variance a : ℝ) * x a) = _
    rw [Measure.pi_map_pi]
    congr 2 with a
    rw [ProbabilityTheory.gaussianReal_map_const_mul]
    simp [Real.sq_sqrt (NNReal.coe_nonneg (variance a))]
    all_goals fun_prop
  · exact measurable_standardToForm
  · fun_prop

end Kostlan
end AverageCase
end OptimalConvergenceRates

end
