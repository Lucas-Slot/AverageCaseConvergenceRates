import OptimalConvergenceRates.AverageCase.UpperBounds.DetectorKernelAnalyticReduction
import OptimalConvergenceRates.AverageCase.UpperBounds.TwoChartDetector

/-!
# End-to-end exponent-five theorem from the two rational charts

This final adapter exposes the chart structure of the probabilistic input explicitly.  A bad
polynomial may be detected in either stereographic chart; per-chart expectation estimates are
then summed before the proved Fatou and normalization pipeline is applied.
-/

open MeasureTheory
open scoped ProbabilityTheory

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan

structure ExponentFiveTwoChartDetectorKernelInputs (n D : ℕ)
    (_hn : 3 ≤ n) (_hD : 2 ≤ D) (_hEven : Even D) where
  twoChartWeightedDetectorEstimates :
    HasRequiredLocalTwoChartWeightedDetectorEstimates n D
  projectedFactorSeminorm : HasProjectedFactorSeminormInputExponentFive n D

theorem ExponentFiveTwoChartDetectorKernelInputs.toDetectorKernelInputs
    {n D : ℕ} {hn : 3 ≤ n} {hD : 2 ≤ D} {hEven : Even D}
    (h : ExponentFiveTwoChartDetectorKernelInputs n D hn hD hEven) :
    ExponentFiveDetectorKernelInputs n D hn hD hEven where
  weightedDetectorEstimates :=
    hasRequiredLocalWeightedDetectorEstimates_of_twoChart
      h.twoChartWeightedDetectorEstimates
  projectedFactorSeminorm := h.projectedFactorSeminorm

/-- Raw and normalized Kostlan expectations of the repository's sphere-SOS error decay as
`O((s+1)⁻⁵)` from the explicit two-chart detector and projected kernel-seminorm inputs. -/
theorem kostlan_raw_and_normalized_meanGap_upper_five_of_twoChartDetectorKernel_inputs
    {n D : ℕ} {hn : 3 ≤ n} {hD : 2 ≤ D} {hEven : Even D}
    (h : ExponentFiveTwoChartDetectorKernelInputs n D hn hD hEven) :
    ∃ (C : ℝ) (s₀ : ℕ), 0 < C ∧ ∀ s : ℕ, s₀ ≤ s →
      Integrable (fun G : Form n D ↦ sphereSOSError G.toMvPolynomial s) (law n D) ∧
      Integrable
        (fun G : Form n D ↦ sphereSOSError G.bwNormalize.toMvPolynomial s) (law n D) ∧
      (law n D)[fun G : Form n D ↦ sphereSOSError G.toMvPolynomial s] ≤
        C / ((s : ℝ) + 1) ^ 5 ∧
      (law n D)[fun G : Form n D ↦ sphereSOSError G.bwNormalize.toMvPolynomial s] ≤
        C / ((s : ℝ) + 1) ^ 5 :=
  kostlan_raw_and_normalized_meanGap_upper_five_of_detectorKernel_inputs
    h.toDetectorKernelInputs

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
