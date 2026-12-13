import OptimalConvergenceRates.AverageCase.UpperBounds.C1ChartDetectorKernelReduction
import OptimalConvergenceRates.AverageCase.UpperBounds.KostlanChartDetectorMeasurable

/-!
# Exponent five from jointly measurable chart data

This adapter removes measurability of the already-integrated detector from the end-to-end
input.  The probabilistic input is now expressed in terms of the actual jointly measurable
chart gradient, Jacobian, and minimum-stretch functions, regular witnesses, and the two
weighted expected-detector estimates.
-/

open MeasureTheory
open scoped ProbabilityTheory

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan

structure ExponentFiveAnalyticChartDetectorKernelInputs (d n D : ℕ)
    (_hn : 3 ≤ n) (_hD : 2 ≤ D) (_hEven : Even D) where
  chartDetectorData : HasRequiredLocalTwoChartC1DetectorAnalyticData d n D
  projectedFactorSeminorm : HasProjectedFactorSeminormInputExponentFive n D

theorem ExponentFiveAnalyticChartDetectorKernelInputs.toC1ChartDetectorKernelInputs
    {d n D : ℕ} {hn : 3 ≤ n} {hD : 2 ≤ D} {hEven : Even D}
    (h : ExponentFiveAnalyticChartDetectorKernelInputs d n D hn hD hEven) :
    ExponentFiveC1ChartDetectorKernelInputs d n D hn hD hEven where
  c1ChartDetectorEstimates :=
    hasRequiredLocalTwoChartC1DetectorEstimates_of_analyticData h.chartDetectorData
  projectedFactorSeminorm := h.projectedFactorSeminorm

/-- Raw and normalized Kostlan expectations of the sphere-SOS error decay as
`O((s+1)⁻⁵)` from jointly measurable `C¹` chart data, their weighted detector estimates,
and the projected kernel-seminorm input. -/
theorem kostlan_raw_and_normalized_meanGap_upper_five_of_analyticChartDetectorKernel_inputs
    {d n D : ℕ} {hn : 3 ≤ n} {hD : 2 ≤ D} {hEven : Even D}
    (h : ExponentFiveAnalyticChartDetectorKernelInputs d n D hn hD hEven) :
    ∃ (C : ℝ) (s₀ : ℕ), 0 < C ∧ ∀ s : ℕ, s₀ ≤ s →
      Integrable (fun G : Form n D ↦ sphereSOSError G.toMvPolynomial s) (law n D) ∧
      Integrable
        (fun G : Form n D ↦ sphereSOSError G.bwNormalize.toMvPolynomial s) (law n D) ∧
      (law n D)[fun G : Form n D ↦ sphereSOSError G.toMvPolynomial s] ≤
        C / ((s : ℝ) + 1) ^ 5 ∧
      (law n D)[fun G : Form n D ↦ sphereSOSError G.bwNormalize.toMvPolynomial s] ≤
        C / ((s : ℝ) + 1) ^ 5 :=
  kostlan_raw_and_normalized_meanGap_upper_five_of_c1ChartDetectorKernel_inputs
    h.toC1ChartDetectorKernelInputs

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
