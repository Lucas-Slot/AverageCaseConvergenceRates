import OptimalConvergenceRates.AverageCase.UpperBounds.KostlanChartDetector
import OptimalConvergenceRates.AverageCase.UpperBounds.TwoChartDetectorKernelReduction

/-!
# Exponent five from concrete `C¹` chart detectors and kernel seminorms

The probabilistic half of this reduction is now stated with the actual chart-gradient maps,
their derivative determinants, their minimum stretches, and regular-zero witnesses.  This is
the closest current theorem to the argument in `WeakAverageUpper.tex`.
-/

open MeasureTheory
open scoped ProbabilityTheory

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan

structure ExponentFiveC1ChartDetectorKernelInputs (d n D : ℕ)
    (_hn : 3 ≤ n) (_hD : 2 ≤ D) (_hEven : Even D) where
  c1ChartDetectorEstimates : HasRequiredLocalTwoChartC1DetectorEstimates d n D
  projectedFactorSeminorm : HasProjectedFactorSeminormInputExponentFive n D

theorem ExponentFiveC1ChartDetectorKernelInputs.toTwoChartDetectorKernelInputs
    {d n D : ℕ} {hn : 3 ≤ n} {hD : 2 ≤ D} {hEven : Even D}
    (h : ExponentFiveC1ChartDetectorKernelInputs d n D hn hD hEven) :
    ExponentFiveTwoChartDetectorKernelInputs n D hn hD hEven where
  twoChartWeightedDetectorEstimates :=
    hasRequiredLocalTwoChartWeightedDetectorEstimates_of_c1
      h.c1ChartDetectorEstimates
  projectedFactorSeminorm := h.projectedFactorSeminorm

/-- Raw and normalized expected sphere-SOS errors decay as `O((s+1)⁻⁵)` from concrete `C¹`
two-chart detector estimates and the projected factor seminorm estimate. -/
theorem kostlan_raw_and_normalized_meanGap_upper_five_of_c1ChartDetectorKernel_inputs
    {d n D : ℕ} {hn : 3 ≤ n} {hD : 2 ≤ D} {hEven : Even D}
    (h : ExponentFiveC1ChartDetectorKernelInputs d n D hn hD hEven) :
    ∃ (C : ℝ) (s₀ : ℕ), 0 < C ∧ ∀ s : ℕ, s₀ ≤ s →
      Integrable (fun G : Form n D ↦ sphereSOSError G.toMvPolynomial s) (law n D) ∧
      Integrable
        (fun G : Form n D ↦ sphereSOSError G.bwNormalize.toMvPolynomial s) (law n D) ∧
      (law n D)[fun G : Form n D ↦ sphereSOSError G.toMvPolynomial s] ≤
        C / ((s : ℝ) + 1) ^ 5 ∧
      (law n D)[fun G : Form n D ↦ sphereSOSError G.bwNormalize.toMvPolynomial s] ≤
        C / ((s : ℝ) + 1) ^ 5 :=
  kostlan_raw_and_normalized_meanGap_upper_five_of_twoChartDetectorKernel_inputs
    h.toTwoChartDetectorKernelInputs

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
