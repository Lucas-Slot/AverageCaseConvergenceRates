import OptimalConvergenceRates.AverageCase.UpperBounds.KernelSeminormAnalyticReduction
import OptimalConvergenceRates.AverageCase.UpperBounds.WeightedDetectorTail
import OptimalConvergenceRates.AverageCase.UpperBounds.KostlanChartRegularity

/-!
# Exponent-five reduction to detector expectations and one kernel seminorm estimate

This is the sharpest end-to-end conditional theorem in the current development.  Its
hypotheses are the analytic statements that still have to be extracted from the Kostlan chart
jets and the quadratic-patch construction; all event normalization, Fatou transfer, Boolean
iteration, polynomial realization, SOS repair, and expectation assembly are downstream
theorems.
-/

open MeasureTheory
open scoped ProbabilityTheory

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan

/-- Remaining concrete inputs for exponent five: norm-weighted two-chart detector estimates
at weights zero and four, plus the one-step kernel estimate and order-24 projected seminorm
bound for the patched factor family. -/
structure ExponentFiveDetectorKernelInputs (n D : ℕ)
    (_hn : 3 ≤ n) (_hD : 2 ≤ D) (_hEven : Even D) where
  weightedDetectorEstimates : HasRequiredLocalWeightedDetectorEstimates n D
  projectedFactorSeminorm : HasProjectedFactorSeminormInputExponentFive n D

theorem ExponentFiveDetectorKernelInputs.toKernelSeminormInputs
    {n D : ℕ} {hn : 3 ≤ n} {hD : 2 ≤ D} {hEven : Even D}
    (h : ExponentFiveDetectorKernelInputs n D hn hD hEven) :
    ExponentFiveKernelSeminormInputs n D hn hD hEven where
  localSmallHessianTails :=
    hasRequiredLocalLIntegralSmallHessianTails_of_detectorEstimates
      h.weightedDetectorEstimates
  projectedFactorSeminorm := h.projectedFactorSeminorm

/-- Raw and normalized expected sphere-SOS errors decay with exponent five once the explicit
weighted detector and projected-kernel-seminorm estimates are established. -/
theorem kostlan_raw_and_normalized_meanGap_upper_five_of_detectorKernel_inputs
    {n D : ℕ} {hn : 3 ≤ n} {hD : 2 ≤ D} {hEven : Even D}
    (h : ExponentFiveDetectorKernelInputs n D hn hD hEven) :
    ∃ (C : ℝ) (s₀ : ℕ), 0 < C ∧ ∀ s : ℕ, s₀ ≤ s →
      Integrable (fun G : Form n D ↦ sphereSOSError G.toMvPolynomial s) (law n D) ∧
      Integrable
        (fun G : Form n D ↦ sphereSOSError G.bwNormalize.toMvPolynomial s) (law n D) ∧
      (law n D)[fun G : Form n D ↦ sphereSOSError G.toMvPolynomial s] ≤
        C / ((s : ℝ) + 1) ^ 5 ∧
      (law n D)[fun G : Form n D ↦ sphereSOSError G.bwNormalize.toMvPolynomial s] ≤
        C / ((s : ℝ) + 1) ^ 5 :=
  kostlan_raw_and_normalized_meanGap_upper_five_of_kernelSeminorm_inputs
    h.toKernelSeminormInputs

/-- Once the deterministic projected-factor kernel estimate is supplied, the local analytic
inputs are unconditional: the weighted small-Hessian tails now come from the concrete Kostlan
chart calculation. -/
theorem exponentFiveLocalAnalyticInputs_of_projectedKernelEstimate
    {n D : ℕ} {hn : 3 ≤ n} {hD : 2 ≤ D} {hEven : Even D}
    (h : HasProjectedFactorKernelEstimateExponentFive n D) :
    ExponentFiveLocalAnalyticInputs n D hn hD hEven where
  localSmallHessianTails :=
    hasRequiredLocalLIntegralSmallHessianTails_of_three_le hn hD hEven
  conditionedFactors :=
    hasConditionedFactorApproximationExponentFive_of_projectedKernelEstimate hn h

/-- The exponent-five expectation theorem reduced to its single remaining, honest deterministic
input.  No probabilistic premise remains. -/
theorem kostlan_raw_and_normalized_meanGap_upper_five_of_projectedKernelEstimate
    {n D : ℕ} {hn : 3 ≤ n} {hD : 2 ≤ D} {hEven : Even D}
    (h : HasProjectedFactorKernelEstimateExponentFive n D) :
    ∃ (C : ℝ) (s₀ : ℕ), 0 < C ∧ ∀ s : ℕ, s₀ ≤ s →
      Integrable (fun G : Form n D ↦ sphereSOSError G.toMvPolynomial s) (law n D) ∧
      Integrable
        (fun G : Form n D ↦ sphereSOSError G.bwNormalize.toMvPolynomial s) (law n D) ∧
      (law n D)[fun G : Form n D ↦ sphereSOSError G.toMvPolynomial s] ≤
        C / ((s : ℝ) + 1) ^ 5 ∧
      (law n D)[fun G : Form n D ↦ sphereSOSError G.bwNormalize.toMvPolynomial s] ≤
        C / ((s : ℝ) + 1) ^ 5 :=
  kostlan_raw_and_normalized_meanGap_upper_five_of_local_inputs
    (hn := hn) (hD := hD) (hEven := hEven)
    (exponentFiveLocalAnalyticInputs_of_projectedKernelEstimate
      (hn := hn) (hD := hD) (hEven := hEven) h)

/-- The local exponent-five inputs follow from the concrete order-24 rotation-jet bounds on
smooth ambient extensions of the patched factor family. -/
theorem exponentFiveLocalAnalyticInputs_of_rotationJetInput
    {n D : ℕ} {hn : 3 ≤ n} {hD : 2 ≤ D} {hEven : Even D}
    (h : HasProjectedFactorRotationJetInputExponentFive n D) :
    ExponentFiveLocalAnalyticInputs n D hn hD hEven :=
  exponentFiveLocalAnalyticInputs_of_projectedKernelEstimate
    (hasProjectedFactorKernelEstimateExponentFive_of_rotationJetInput hn h)

/-- The raw and normalized expected sphere-SOS errors have exponent five once the remaining
patched-factor construction supplies its natural order-24 rotation-jet bounds. -/
theorem kostlan_raw_and_normalized_meanGap_upper_five_of_rotationJetInput
    {n D : ℕ} {hn : 3 ≤ n} {hD : 2 ≤ D} {hEven : Even D}
    (h : HasProjectedFactorRotationJetInputExponentFive n D) :
    ∃ (C : ℝ) (s₀ : ℕ), 0 < C ∧ ∀ s : ℕ, s₀ ≤ s →
      Integrable (fun G : Form n D ↦ sphereSOSError G.toMvPolynomial s) (law n D) ∧
      Integrable
        (fun G : Form n D ↦ sphereSOSError G.bwNormalize.toMvPolynomial s) (law n D) ∧
      (law n D)[fun G : Form n D ↦ sphereSOSError G.toMvPolynomial s] ≤
        C / ((s : ℝ) + 1) ^ 5 ∧
      (law n D)[fun G : Form n D ↦ sphereSOSError G.bwNormalize.toMvPolynomial s] ≤
        C / ((s : ℝ) + 1) ^ 5 :=
  kostlan_raw_and_normalized_meanGap_upper_five_of_projectedKernelEstimate
    (hn := hn) (hD := hD) (hEven := hEven)
    (hasProjectedFactorKernelEstimateExponentFive_of_rotationJetInput hn h)
/-- The complete local exponent-five inputs follow directly from the natural vector-valued
rotation-jet contract supplied by the patch construction. -/
theorem exponentFiveLocalAnalyticInputs_of_vectorRotationJetInput
    {n D : ℕ} {hn : 3 ≤ n} {hD : 2 ≤ D} {hEven : Even D}
    (h : HasProjectedFactorVectorRotationJetInputExponentFive n D) :
    ExponentFiveLocalAnalyticInputs n D hn hD hEven :=
  exponentFiveLocalAnalyticInputs_of_rotationJetInput h.toRotationJetInput

/-- Raw and normalized Kostlan expected sphere-SOS errors have exponent five once the concrete
patch construction supplies its finite Euclidean vector rotation-jet bound. -/
theorem kostlan_raw_and_normalized_meanGap_upper_five_of_vectorRotationJetInput
    {n D : ℕ} {hn : 3 ≤ n} {hD : 2 ≤ D} {hEven : Even D}
    (h : HasProjectedFactorVectorRotationJetInputExponentFive n D) :
    ∃ (C : ℝ) (s₀ : ℕ), 0 < C ∧ ∀ s : ℕ, s₀ ≤ s →
      Integrable (fun G : Form n D ↦ sphereSOSError G.toMvPolynomial s) (law n D) ∧
      Integrable
        (fun G : Form n D ↦ sphereSOSError G.bwNormalize.toMvPolynomial s) (law n D) ∧
      (law n D)[fun G : Form n D ↦ sphereSOSError G.toMvPolynomial s] ≤
        C / ((s : ℝ) + 1) ^ 5 ∧
      (law n D)[fun G : Form n D ↦ sphereSOSError G.bwNormalize.toMvPolynomial s] ≤
        C / ((s : ℝ) + 1) ^ 5 :=
  kostlan_raw_and_normalized_meanGap_upper_five_of_rotationJetInput
    (hn := hn) (hD := hD) (hEven := hEven) h.toRotationJetInput
/-- The local exponent-five inputs follow from the sharp natural per-order squared rotation-jet
bounds produced by the patch derivative bookkeeping. -/
theorem exponentFiveLocalAnalyticInputs_of_naturalScaleRotationJetInput
    {n D : ℕ} {hn : 3 ≤ n} {hD : 2 ≤ D} {hEven : Even D}
    (h : HasProjectedFactorNaturalScaleRotationJetInputExponentFive n D) :
    ExponentFiveLocalAnalyticInputs n D hn hD hEven :=
  exponentFiveLocalAnalyticInputs_of_vectorRotationJetInput h.toVectorRotationJetInput

/-- Raw and normalized Kostlan expected sphere-SOS errors have exponent five from the natural
per-order squared rotation-jet contract. -/
theorem kostlan_raw_and_normalized_meanGap_upper_five_of_naturalScaleRotationJetInput
    {n D : ℕ} {hn : 3 ≤ n} {hD : 2 ≤ D} {hEven : Even D}
    (h : HasProjectedFactorNaturalScaleRotationJetInputExponentFive n D) :
    ∃ (C : ℝ) (s₀ : ℕ), 0 < C ∧ ∀ s : ℕ, s₀ ≤ s →
      Integrable (fun G : Form n D ↦ sphereSOSError G.toMvPolynomial s) (law n D) ∧
      Integrable
        (fun G : Form n D ↦ sphereSOSError G.bwNormalize.toMvPolynomial s) (law n D) ∧
      (law n D)[fun G : Form n D ↦ sphereSOSError G.toMvPolynomial s] ≤
        C / ((s : ℝ) + 1) ^ 5 ∧
      (law n D)[fun G : Form n D ↦ sphereSOSError G.bwNormalize.toMvPolynomial s] ≤
        C / ((s : ℝ) + 1) ^ 5 :=
  kostlan_raw_and_normalized_meanGap_upper_five_of_vectorRotationJetInput
    (hn := hn) (hD := hD) (hEven := hEven) h.toVectorRotationJetInput
/-- The complete local exponent-five inputs now require only the amplitude-free concrete patch
construction: exact factors, compatible ambient extensions, and natural squared rotation jets. -/
theorem exponentFiveLocalAnalyticInputs_of_naturalScaleRotationJetConstruction
    {n D : ℕ} {hn : 3 ≤ n} {hD : 2 ≤ D} {hEven : Even D}
    (h : HasProjectedFactorNaturalScaleRotationJetConstruction n D) :
    ExponentFiveLocalAnalyticInputs n D hn hD hEven :=
  exponentFiveLocalAnalyticInputs_of_naturalScaleRotationJetInput
    (h.toNaturalScaleInput (by omega))

/-- Raw and normalized Kostlan expected sphere-SOS errors have exponent five from the
amplitude-free concrete patch construction. -/
theorem kostlan_raw_and_normalized_meanGap_upper_five_of_naturalScaleRotationJetConstruction
    {n D : ℕ} {hn : 3 ≤ n} {hD : 2 ≤ D} {hEven : Even D}
    (h : HasProjectedFactorNaturalScaleRotationJetConstruction n D) :
    ∃ (C : ℝ) (s₀ : ℕ), 0 < C ∧ ∀ s : ℕ, s₀ ≤ s →
      Integrable (fun G : Form n D ↦ sphereSOSError G.toMvPolynomial s) (law n D) ∧
      Integrable
        (fun G : Form n D ↦ sphereSOSError G.bwNormalize.toMvPolynomial s) (law n D) ∧
      (law n D)[fun G : Form n D ↦ sphereSOSError G.toMvPolynomial s] ≤
        C / ((s : ℝ) + 1) ^ 5 ∧
      (law n D)[fun G : Form n D ↦ sphereSOSError G.bwNormalize.toMvPolynomial s] ≤
        C / ((s : ℝ) + 1) ^ 5 :=
  kostlan_raw_and_normalized_meanGap_upper_five_of_naturalScaleRotationJetInput
    (hn := hn) (hD := hD) (hEven := hEven)
    (h.toNaturalScaleInput (by omega))

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
