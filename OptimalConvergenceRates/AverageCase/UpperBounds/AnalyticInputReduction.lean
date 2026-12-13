import OptimalConvergenceRates.AverageCase.UpperBounds.AnalyticInputsExponentFive
import OptimalConvergenceRates.AverageCase.UpperBounds.ConditionedFactorApproximation
import OptimalConvergenceRates.AverageCase.UpperBounds.SmallHessianTailGlobal

/-!
# Reduced analytic inputs for exponent five

The public expectation theorem can now be fed the two local statements produced directly by the
detector and filtered-factor constructions.  All large-threshold, SOS-repair, hierarchy-order,
and normalization bookkeeping is discharged by proved adapters.
-/

open MeasureTheory
open scoped ProbabilityTheory

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan

/-- The remaining local analytic content of the exponent-five proof. -/
structure ExponentFiveLocalAnalyticInputs (n D : ℕ)
    (_hn : 3 ≤ n) (_hD : 2 ≤ D) (_hEven : Even D) where
  localSmallHessianTails : HasRequiredLocalLIntegralSmallHessianTails n D
  conditionedFactors : HasConditionedFactorApproximationExponentFive n D

/-- Local detector tails and concrete filtered factors supply the analytic inputs expected by
the existing averaging theorem. -/
theorem exponentFiveAnalyticInputs_of_local {n D : ℕ}
    {hn : 3 ≤ n} {hD : 2 ≤ D} {hEven : Even D}
    (h : ExponentFiveLocalAnalyticInputs n D hn hD hEven) :
    ExponentFiveAnalyticInputs n D hn hD hEven where
  rawSmallHessianTails :=
    hasRequiredLIntegralSmallHessianTails_of_local h.localSmallHessianTails
  conditionedCertificate :=
    hasConditionedCertificateExponentFive_of_factors hn h.conditionedFactors

/-- Combined raw and normalized exponent-five upper bound from the reduced local inputs. -/
theorem kostlan_raw_and_normalized_meanGap_upper_five_of_local_inputs
    {n D : ℕ} {hn : 3 ≤ n} {hD : 2 ≤ D} {hEven : Even D}
    (h : ExponentFiveLocalAnalyticInputs n D hn hD hEven) :
    ∃ (C : ℝ) (s₀ : ℕ), 0 < C ∧ ∀ s : ℕ, s₀ ≤ s →
      Integrable (fun G : Form n D ↦ sphereSOSError G.toMvPolynomial s) (law n D) ∧
      Integrable
        (fun G : Form n D ↦ sphereSOSError G.bwNormalize.toMvPolynomial s) (law n D) ∧
      (law n D)[fun G : Form n D ↦ sphereSOSError G.toMvPolynomial s] ≤
        C / ((s : ℝ) + 1) ^ 5 ∧
      (law n D)[fun G : Form n D ↦ sphereSOSError G.bwNormalize.toMvPolynomial s] ≤
        C / ((s : ℝ) + 1) ^ 5 :=
  kostlan_raw_and_normalized_meanGap_upper_five_of_analytic_inputs
    (exponentFiveAnalyticInputs_of_local h)

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
