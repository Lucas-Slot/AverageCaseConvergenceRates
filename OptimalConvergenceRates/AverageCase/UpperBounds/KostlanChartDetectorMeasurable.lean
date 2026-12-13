import Mathlib.MeasureTheory.Integral.Prod
import OptimalConvergenceRates.AverageCase.UpperBounds.KostlanChartDetector

/-!
# Measurability of coefficient-dependent chart detectors

Joint measurability of a chart gradient, its derivative determinant, and its minimum stretch
implies measurability of the resulting parameterized regular-zero detector.  This removes
measurability of the already-integrated detector from the probabilistic input contract.
-/

open MeasureTheory Set

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan

/-- A regular-zero detector is measurable in an external parameter when all three pieces of
its pointwise integrand are jointly measurable in the parameter and chart coordinate. -/
theorem measurable_regularZeroDetector_parameter
    {α : Type*} [MeasurableSpace α] {d : ℕ}
    (Z : α → (Fin d → ℝ) → (Fin d → ℝ))
    (jacobian minStretch : α → (Fin d → ℝ) → ℝ)
    (η eps : ℝ)
    (hZ : Measurable (Function.uncurry Z))
    (hjacobian : Measurable (Function.uncurry jacobian))
    (hminStretch : Measurable (Function.uncurry minStretch)) :
    Measurable
      (fun a ↦ regularZeroDetector (Z a) (jacobian a) (minStretch a) η eps) := by
  have hnormZ : Measurable (fun p : α × (Fin d → ℝ) ↦
      euclideanNorm (Z p.1 p.2)) :=
    continuous_euclideanNorm.measurable.comp hZ
  have hcondition : MeasurableSet {p : α × (Fin d → ℝ) |
      euclideanNorm (Z p.1 p.2) < η ∧ minStretch p.1 p.2 < 8 * eps} :=
    (measurableSet_lt hnormZ measurable_const).inter
      (measurableSet_lt hminStretch measurable_const)
  have hintegrand : Measurable (fun p : α × (Fin d → ℝ) ↦
      if euclideanNorm (Z p.1 p.2) < η ∧ minStretch p.1 p.2 < 8 * eps then
        ENNReal.ofReal (jacobian p.1 p.2)
      else 0) :=
    Measurable.ite hcondition
      (ENNReal.measurable_ofReal.comp hjacobian) measurable_const
  unfold regularZeroDetector
  apply measurable_const.mul
  exact hintegrand.lintegral_prod_right

/-- The norm-weighted chart detector is measurable from the corresponding joint chart data. -/
theorem measurable_weighted_chartRegularZeroDetector
    {d n D q : ℕ}
    (Z : Form n D → (Fin d → ℝ) → (Fin d → ℝ))
    (jacobian minStretch : Form n D → (Fin d → ℝ) → ℝ)
    (eps : ℝ) (j : ℕ)
    (hZ : Measurable (Function.uncurry Z))
    (hjacobian : Measurable (Function.uncurry jacobian))
    (hminStretch : Measurable (Function.uncurry minStretch)) :
    Measurable (fun G : Form n D ↦ ENNReal.ofReal (G.bwNorm ^ q) *
      chartRegularZeroDetector Z jacobian minStretch eps j G) := by
  apply (ENNReal.measurable_ofReal.comp (Form.measurable_bwNorm.pow_const q)).mul
  exact measurable_regularZeroDetector_parameter Z jacobian minStretch
    (detectorScale j) eps hZ hjacobian hminStretch

/-- Concrete detector data stated before parameterized integration.  The six measurability
fields concern finite-dimensional chart expressions directly; the two expectation fields are
the remaining Tonelli and frozen-Gaussian estimates. -/
structure HasLocalTwoChartC1DetectorAnalyticData (d n D q : ℕ) where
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
  measurable_ZPlus : Measurable (Function.uncurry ZPlus)
  measurable_ZMinus : Measurable (Function.uncurry ZMinus)
  measurable_jacobianPlus : Measurable (Function.uncurry jacobianPlus)
  measurable_jacobianMinus : Measurable (Function.uncurry jacobianMinus)
  measurable_minStretchPlus : Measurable (Function.uncurry minStretchPlus)
  measurable_minStretchMinus : Measurable (Function.uncurry minStretchMinus)
  regularWitnesses : ∀ eps, 0 < eps → eps ≤ eps0 →
    ∀ᵐ G ∂(law n D), SmallCriticalHessian G eps →
      Nonempty
        (RegularZeroC1Witness (ZPlus G) (jacobianPlus G) (minStretchPlus G) eps) ∨
      Nonempty
        (RegularZeroC1Witness (ZMinus G) (jacobianMinus G) (minStretchMinus G) eps)
  expected_weighted_plus_le : ∀ eps, 0 < eps → eps ≤ eps0 → ∀ j,
    ∫⁻ G, ENNReal.ofReal (G.bwNorm ^ q) *
      chartRegularZeroDetector ZPlus jacobianPlus minStretchPlus eps j G ∂(law n D) ≤
        ENNReal.ofReal (C * eps ^ 2)
  expected_weighted_minus_le : ∀ eps, 0 < eps → eps ≤ eps0 → ∀ j,
    ∫⁻ G, ENNReal.ofReal (G.bwNorm ^ q) *
      chartRegularZeroDetector ZMinus jacobianMinus minStretchMinus eps j G ∂(law n D) ≤
        ENNReal.ofReal (C * eps ^ 2)

/-- Joint measurability of the chart data supplies the integrated-detector measurability
required by `HasLocalTwoChartC1DetectorEstimate`. -/
def HasLocalTwoChartC1DetectorAnalyticData.toC1DetectorEstimate
    {d n D q : ℕ} (h : HasLocalTwoChartC1DetectorAnalyticData d n D q) :
    HasLocalTwoChartC1DetectorEstimate d n D q where
  dimension_pos := h.dimension_pos
  C := h.C
  eps0 := h.eps0
  C_pos := h.C_pos
  eps0_pos := h.eps0_pos
  ZPlus := h.ZPlus
  ZMinus := h.ZMinus
  jacobianPlus := h.jacobianPlus
  jacobianMinus := h.jacobianMinus
  minStretchPlus := h.minStretchPlus
  minStretchMinus := h.minStretchMinus
  regularWitnesses := h.regularWitnesses
  measurable_weighted_plus := fun eps j ↦
    measurable_weighted_chartRegularZeroDetector h.ZPlus h.jacobianPlus
      h.minStretchPlus eps j h.measurable_ZPlus h.measurable_jacobianPlus
        h.measurable_minStretchPlus
  measurable_weighted_minus := fun eps j ↦
    measurable_weighted_chartRegularZeroDetector h.ZMinus h.jacobianMinus
      h.minStretchMinus eps j h.measurable_ZMinus h.measurable_jacobianMinus
        h.measurable_minStretchMinus
  expected_weighted_plus_le := h.expected_weighted_plus_le
  expected_weighted_minus_le := h.expected_weighted_minus_le

theorem HasLocalTwoChartC1DetectorAnalyticData.toLocalLIntegralWeightedSmallHessianTail
    {d n D q : ℕ} (h : HasLocalTwoChartC1DetectorAnalyticData d n D q) :
    HasLocalLIntegralWeightedSmallHessianTail n D q :=
  h.toC1DetectorEstimate.toLocalLIntegralWeightedSmallHessianTail

/-- Jointly measurable concrete chart inputs at weights zero and four. -/
def HasRequiredLocalTwoChartC1DetectorAnalyticData (d n D : ℕ) : Prop :=
  Nonempty (HasLocalTwoChartC1DetectorAnalyticData d n D 0) ∧
    Nonempty (HasLocalTwoChartC1DetectorAnalyticData d n D 4)

theorem hasRequiredLocalTwoChartC1DetectorEstimates_of_analyticData
    {d n D : ℕ} (h : HasRequiredLocalTwoChartC1DetectorAnalyticData d n D) :
    HasRequiredLocalTwoChartC1DetectorEstimates d n D := by
  obtain ⟨hzero⟩ := h.1
  obtain ⟨hfour⟩ := h.2
  exact ⟨⟨hzero.toC1DetectorEstimate⟩, ⟨hfour.toC1DetectorEstimate⟩⟩

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
