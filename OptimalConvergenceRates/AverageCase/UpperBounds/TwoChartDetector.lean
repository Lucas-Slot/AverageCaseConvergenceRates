import OptimalConvergenceRates.AverageCase.UpperBounds.WeightedDetectorTail

/-!
# Combining the two rational-chart detectors

The sphere is covered by two inner stereographic charts.  This module proves the finite-sum
bookkeeping needed to combine their detector liminfs and expectation bounds without changing
the quadratic power of `eps`.
-/

open MeasureTheory Filter

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan

/-- Sum of the plus- and minus-chart detector families. -/
def twoChartDetector {α : Type*}
    (Iplus Iminus : ℕ → α → ENNReal) : ℕ → α → ENNReal :=
  fun j x ↦ Iplus j x + Iminus j x

theorem component_liminf_le_twoChartDetector_left {α : Type*}
    (Iplus Iminus : ℕ → α → ENNReal) (x : α) :
    liminf (fun j ↦ Iplus j x) atTop ≤
      liminf (fun j ↦ twoChartDetector Iplus Iminus j x) atTop := by
  exact Filter.liminf_le_liminf
    (Eventually.of_forall fun j ↦ self_le_add_right (Iplus j x) (Iminus j x))
    (by isBoundedDefault) (by isBoundedDefault)

theorem component_liminf_le_twoChartDetector_right {α : Type*}
    (Iplus Iminus : ℕ → α → ENNReal) (x : α) :
    liminf (fun j ↦ Iminus j x) atTop ≤
      liminf (fun j ↦ twoChartDetector Iplus Iminus j x) atTop := by
  exact Filter.liminf_le_liminf
    (Eventually.of_forall fun j ↦ self_le_add_left (Iminus j x) (Iplus j x))
    (by isBoundedDefault) (by isBoundedDefault)

/-- Per-chart version of the local weighted detector estimate.  Its `detects` field allows
each bad polynomial to choose the chart containing its critical point. -/
structure HasLocalTwoChartWeightedDetectorEstimate (n D q : ℕ) where
  c : ℝ
  C : ℝ
  eps0 : ℝ
  c_pos : 0 < c
  C_pos : 0 < C
  eps0_pos : 0 < eps0
  detectorPlus : ℝ → ℕ → Form n D → ENNReal
  detectorMinus : ℝ → ℕ → Form n D → ENNReal
  measurable_weighted_plus : ∀ eps j, Measurable
    (fun G : Form n D ↦ ENNReal.ofReal (G.bwNorm ^ q) * detectorPlus eps j G)
  measurable_weighted_minus : ∀ eps j, Measurable
    (fun G : Form n D ↦ ENNReal.ofReal (G.bwNorm ^ q) * detectorMinus eps j G)
  detects : ∀ eps, 0 < eps → eps ≤ eps0 →
    ∀ᵐ G ∂(law n D), SmallCriticalHessian G eps →
      ENNReal.ofReal c ≤ liminf (fun j ↦ detectorPlus eps j G) atTop ∨
      ENNReal.ofReal c ≤ liminf (fun j ↦ detectorMinus eps j G) atTop
  expected_weighted_plus_le : ∀ eps, 0 < eps → eps ≤ eps0 → ∀ j,
    ∫⁻ G, ENNReal.ofReal (G.bwNorm ^ q) * detectorPlus eps j G ∂(law n D) ≤
      ENNReal.ofReal (C * eps ^ 2)
  expected_weighted_minus_le : ∀ eps, 0 < eps → eps ≤ eps0 → ∀ j,
    ∫⁻ G, ENNReal.ofReal (G.bwNorm ^ q) * detectorMinus eps j G ∂(law n D) ≤
      ENNReal.ofReal (C * eps ^ 2)

/-- Adding the two charts doubles only the harmless constant. -/
def HasLocalTwoChartWeightedDetectorEstimate.toLocalWeightedDetectorEstimate
    {n D q : ℕ} (h : HasLocalTwoChartWeightedDetectorEstimate n D q) :
    HasLocalWeightedDetectorEstimate n D q where
  c := h.c
  C := 2 * h.C
  eps0 := h.eps0
  c_pos := h.c_pos
  C_pos := mul_pos (by norm_num) h.C_pos
  eps0_pos := h.eps0_pos
  detector := fun eps G j ↦
    twoChartDetector (h.detectorPlus eps) (h.detectorMinus eps) j G
  measurable_weighted := by
    intro eps j
    simp only [twoChartDetector, mul_add]
    convert (h.measurable_weighted_plus eps j).add
      (h.measurable_weighted_minus eps j) using 1
  detects := by
    intro eps heps heps0
    filter_upwards [h.detects eps heps heps0] with G hG
    intro hbad
    rcases hG hbad with hp | hm
    · exact hp.trans (component_liminf_le_twoChartDetector_left
        (h.detectorPlus eps) (h.detectorMinus eps) G)
    · exact hm.trans (component_liminf_le_twoChartDetector_right
        (h.detectorPlus eps) (h.detectorMinus eps) G)
  expected_weighted_le := by
    intro eps heps heps0 j
    rw [show (fun G : Form n D ↦ ENNReal.ofReal (G.bwNorm ^ q) *
        twoChartDetector (h.detectorPlus eps) (h.detectorMinus eps) j G) =
        (fun G ↦ ENNReal.ofReal (G.bwNorm ^ q) * h.detectorPlus eps j G +
          ENNReal.ofReal (G.bwNorm ^ q) * h.detectorMinus eps j G) by
      funext G
      simp [twoChartDetector, mul_add]]
    rw [lintegral_add_left (h.measurable_weighted_plus eps j)]
    calc
      (∫⁻ G, ENNReal.ofReal (G.bwNorm ^ q) * h.detectorPlus eps j G ∂(law n D)) +
          ∫⁻ G, ENNReal.ofReal (G.bwNorm ^ q) * h.detectorMinus eps j G ∂(law n D)
          ≤ ENNReal.ofReal (h.C * eps ^ 2) + ENNReal.ofReal (h.C * eps ^ 2) :=
        add_le_add (h.expected_weighted_plus_le eps heps heps0 j)
          (h.expected_weighted_minus_le eps heps heps0 j)
      _ = ENNReal.ofReal ((2 * h.C) * eps ^ 2) := by
        rw [← two_mul]
        rw [← ENNReal.ofReal_ofNat,
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        ring

theorem HasLocalTwoChartWeightedDetectorEstimate.toLocalLIntegralWeightedSmallHessianTail
    {n D q : ℕ} (h : HasLocalTwoChartWeightedDetectorEstimate n D q) :
    HasLocalLIntegralWeightedSmallHessianTail n D q :=
  h.toLocalWeightedDetectorEstimate.toLocalLIntegralWeightedSmallHessianTail

/-- Per-chart detector inputs at the two weights used by normalization. -/
def HasRequiredLocalTwoChartWeightedDetectorEstimates (n D : ℕ) : Prop :=
  Nonempty (HasLocalTwoChartWeightedDetectorEstimate n D 0) ∧
    Nonempty (HasLocalTwoChartWeightedDetectorEstimate n D 4)

theorem hasRequiredLocalWeightedDetectorEstimates_of_twoChart
    {n D : ℕ} (h : HasRequiredLocalTwoChartWeightedDetectorEstimates n D) :
    HasRequiredLocalWeightedDetectorEstimates n D := by
  obtain ⟨hzero⟩ := h.1
  obtain ⟨hfour⟩ := h.2
  exact ⟨⟨hzero.toLocalWeightedDetectorEstimate⟩,
    ⟨hfour.toLocalWeightedDetectorEstimate⟩⟩

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
