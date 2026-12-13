import OptimalConvergenceRates.AverageCase.UpperBounds.AnalyticInputReduction
import OptimalConvergenceRates.AverageCase.UpperBounds.ProjectedFactorSeminormReduction

/-!
# Exponent-five reduction to kernel seminorm and detector-tail inputs

This is the most concrete end-to-end upper-bound adapter currently available.  It replaces the
conditioned SOS certificate assumption by continuous factor functions, their order-24 projected
seminorm bound, and the one-step two-derivative estimate for the normalized sphere kernel.
-/

open MeasureTheory
open scoped ProbabilityTheory

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan

/-- The two research-level inputs left after the finite Boolean filter, polynomial realization,
dimension-free scalarization, SOS repair, and all expectation bookkeeping have been proved. -/
structure ExponentFiveKernelSeminormInputs (n D : ℕ)
    (_hn : 3 ≤ n) (_hD : 2 ≤ D) (_hEven : Even D) where
  localSmallHessianTails : HasRequiredLocalLIntegralSmallHessianTails n D
  projectedFactorSeminorm : HasProjectedFactorSeminormInputExponentFive n D

theorem exponentFiveLocalAnalyticInputs_of_kernelSeminorm {n D : ℕ}
    {hn : 3 ≤ n} {hD : 2 ≤ D} {hEven : Even D}
    (h : ExponentFiveKernelSeminormInputs n D hn hD hEven) :
    ExponentFiveLocalAnalyticInputs n D hn hD hEven where
  localSmallHessianTails := h.localSmallHessianTails
  conditionedFactors :=
    hasConditionedFactorApproximationExponentFive_of_projectedKernelEstimate hn
      (hasProjectedFactorKernelEstimateExponentFive_of_seminormInput
        h.projectedFactorSeminorm)

/-- Raw and normalized expected sphere-SOS errors have exponent five once the local weighted
small-Hessian tails and the projected factor seminorm estimate are available. -/
theorem kostlan_raw_and_normalized_meanGap_upper_five_of_kernelSeminorm_inputs
    {n D : ℕ} {hn : 3 ≤ n} {hD : 2 ≤ D} {hEven : Even D}
    (h : ExponentFiveKernelSeminormInputs n D hn hD hEven) :
    ∃ (C : ℝ) (s₀ : ℕ), 0 < C ∧ ∀ s : ℕ, s₀ ≤ s →
      Integrable (fun G : Form n D ↦ sphereSOSError G.toMvPolynomial s) (law n D) ∧
      Integrable
        (fun G : Form n D ↦ sphereSOSError G.bwNormalize.toMvPolynomial s) (law n D) ∧
      (law n D)[fun G : Form n D ↦ sphereSOSError G.toMvPolynomial s] ≤
        C / ((s : ℝ) + 1) ^ 5 ∧
      (law n D)[fun G : Form n D ↦ sphereSOSError G.bwNormalize.toMvPolynomial s] ≤
        C / ((s : ℝ) + 1) ^ 5 :=
  kostlan_raw_and_normalized_meanGap_upper_five_of_local_inputs
    (exponentFiveLocalAnalyticInputs_of_kernelSeminorm h)

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
