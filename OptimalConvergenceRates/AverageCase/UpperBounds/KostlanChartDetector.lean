import OptimalConvergenceRates.AverageCase.UpperBounds.RegularZeroDetectorPointwise
import OptimalConvergenceRates.AverageCase.UpperBounds.TwoChartDetector

/-!
# Concrete `C¹` chart detectors for Kostlan forms

This module specializes the abstract two-chart tail interface to the detector built from a
chart-gradient map, its derivative determinant, and its minimum stretch.  The deterministic
`C¹` theorem now discharges chart coverage: what remains is to construct a regular witness
away from the degenerate null event and to prove the weighted expected-detector bounds.
-/

open MeasureTheory Filter

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan

/-- The regular-zero detector attached to coefficient-dependent chart data. -/
def chartRegularZeroDetector {d n D : ℕ}
    (Z : Form n D → (Fin d → ℝ) → (Fin d → ℝ))
    (jacobian minStretch : Form n D → (Fin d → ℝ) → ℝ)
    (eps : ℝ) (j : ℕ) (G : Form n D) : ENNReal :=
  regularZeroDetector (Z G) (jacobian G) (minStretch G) (detectorScale j) eps

/-- Concrete per-chart input.  `regularWitnesses` includes rational-chart coverage and the
almost-sure removal of degenerate critical points.  The two expectation fields are the
remaining frozen-Gaussian/Tonelli calculation. -/
structure HasLocalTwoChartC1DetectorEstimate (d n D q : ℕ) where
  dimension_pos : 0 < d
  C : ℝ
  eps0 : ℝ
  C_pos : 0 < C
  eps0_pos : 0 < eps0
  ZPlus : Form n D → (Fin d → ℝ) → (Fin d → ℝ)
  ZMinus : Form n D → (Fin d → ℝ) → (Fin d → ℝ)
  jacobianPlus : Form n D → (Fin d → ℝ) → ℝ
  jacobianMinus : Form n D → (Fin d → ℝ) → ℝ
  minStretchPlus : Form n D → (Fin d → ℝ) → ℝ
  minStretchMinus : Form n D → (Fin d → ℝ) → ℝ
  regularWitnesses : ∀ eps, 0 < eps → eps ≤ eps0 →
    ∀ᵐ G ∂(law n D), SmallCriticalHessian G eps →
      Nonempty
        (RegularZeroC1Witness (ZPlus G) (jacobianPlus G) (minStretchPlus G) eps) ∨
      Nonempty
        (RegularZeroC1Witness (ZMinus G) (jacobianMinus G) (minStretchMinus G) eps)
  measurable_weighted_plus : ∀ eps j, Measurable
    (fun G : Form n D ↦ ENNReal.ofReal (G.bwNorm ^ q) *
      chartRegularZeroDetector ZPlus jacobianPlus minStretchPlus eps j G)
  measurable_weighted_minus : ∀ eps j, Measurable
    (fun G : Form n D ↦ ENNReal.ofReal (G.bwNorm ^ q) *
      chartRegularZeroDetector ZMinus jacobianMinus minStretchMinus eps j G)
  expected_weighted_plus_le : ∀ eps, 0 < eps → eps ≤ eps0 → ∀ j,
    ∫⁻ G, ENNReal.ofReal (G.bwNorm ^ q) *
      chartRegularZeroDetector ZPlus jacobianPlus minStretchPlus eps j G ∂(law n D) ≤
        ENNReal.ofReal (C * eps ^ 2)
  expected_weighted_minus_le : ∀ eps, 0 < eps → eps ≤ eps0 → ∀ j,
    ∫⁻ G, ENNReal.ofReal (G.bwNorm ^ q) *
      chartRegularZeroDetector ZMinus jacobianMinus minStretchMinus eps j G ∂(law n D) ≤
        ENNReal.ofReal (C * eps ^ 2)

/-- The pointwise `C¹` theorem supplies the lower liminf in whichever chart carries the
regular critical point. -/
def HasLocalTwoChartC1DetectorEstimate.toTwoChartWeightedDetectorEstimate
    {d n D q : ℕ} (h : HasLocalTwoChartC1DetectorEstimate d n D q) :
    HasLocalTwoChartWeightedDetectorEstimate n D q where
  c := detectorReferenceConstant d
  C := h.C
  eps0 := h.eps0
  c_pos := detectorReferenceConstant_pos h.dimension_pos
  C_pos := h.C_pos
  eps0_pos := h.eps0_pos
  detectorPlus := fun eps j G ↦
    chartRegularZeroDetector h.ZPlus h.jacobianPlus h.minStretchPlus eps j G
  detectorMinus := fun eps j G ↦
    chartRegularZeroDetector h.ZMinus h.jacobianMinus h.minStretchMinus eps j G
  measurable_weighted_plus := h.measurable_weighted_plus
  measurable_weighted_minus := h.measurable_weighted_minus
  detects := by
    intro eps heps heps0
    filter_upwards [h.regularWitnesses eps heps heps0] with G hG
    intro hbad
    rcases hG hbad with hp | hm
    · obtain ⟨w⟩ := hp
      left
      exact regularZeroDetector_liminf_lower_of_c1Witness h.dimension_pos
        (h.ZPlus G) (h.jacobianPlus G) (h.minStretchPlus G) heps w
    · obtain ⟨w⟩ := hm
      right
      exact regularZeroDetector_liminf_lower_of_c1Witness h.dimension_pos
        (h.ZMinus G) (h.jacobianMinus G) (h.minStretchMinus G) heps w
  expected_weighted_plus_le := h.expected_weighted_plus_le
  expected_weighted_minus_le := h.expected_weighted_minus_le

theorem HasLocalTwoChartC1DetectorEstimate.toLocalLIntegralWeightedSmallHessianTail
    {d n D q : ℕ} (h : HasLocalTwoChartC1DetectorEstimate d n D q) :
    HasLocalLIntegralWeightedSmallHessianTail n D q :=
  h.toTwoChartWeightedDetectorEstimate.toLocalLIntegralWeightedSmallHessianTail

/-- Concrete `C¹` chart-detector inputs at weights zero and four. -/
def HasRequiredLocalTwoChartC1DetectorEstimates (d n D : ℕ) : Prop :=
  Nonempty (HasLocalTwoChartC1DetectorEstimate d n D 0) ∧
    Nonempty (HasLocalTwoChartC1DetectorEstimate d n D 4)

theorem hasRequiredLocalTwoChartWeightedDetectorEstimates_of_c1
    {d n D : ℕ} (h : HasRequiredLocalTwoChartC1DetectorEstimates d n D) :
    HasRequiredLocalTwoChartWeightedDetectorEstimates n D := by
  obtain ⟨hzero⟩ := h.1
  obtain ⟨hfour⟩ := h.2
  exact ⟨⟨hzero.toTwoChartWeightedDetectorEstimate⟩,
    ⟨hfour.toTwoChartWeightedDetectorEstimate⟩⟩

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
