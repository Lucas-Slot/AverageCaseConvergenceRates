import OptimalConvergenceRates.AverageCase.UpperBounds.DetectorTailTransfer
import OptimalConvergenceRates.AverageCase.UpperBounds.SmallHessianTailGlobal

/-!
# Weighted regular-zero detectors imply local small-Hessian tails

This file packages the two remaining probabilistic obligations of the detector argument:

* outside a null set, every bad polynomial is seen by the detector in one chart;
* the expectation of the norm-weighted detector is `O(eps²)`, uniformly in its shrinking
  gradient window.

All topological, Fatou, and normalization bookkeeping after those two obligations is proved
here.  The same interface is used at weights `q = 0` and `q = 4`.
-/

open MeasureTheory Filter

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan

/-- Multiplying a detector by a finite nonnegative weight preserves its useful lower-liminf
bound.  Written separately, this is the exact order-theoretic step that retains the
Bombieri--Weyl radius weight through Fatou. -/
theorem ofReal_weight_le_inv_mul_liminf_weighted_detector
    {I : ℕ → ENNReal} {c w : ℝ} (hc : 0 < c)
    (hlim : ENNReal.ofReal c ≤ liminf I atTop) :
    ENNReal.ofReal w ≤ (ENNReal.ofReal c)⁻¹ *
      liminf (fun j ↦ ENNReal.ofReal w * I j) atTop := by
  rw [ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
  have hc0 : ENNReal.ofReal c ≠ 0 := by positivity
  have hctop : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
  calc
    ENNReal.ofReal w =
        (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal c * ENNReal.ofReal w) := by
      rw [ENNReal.inv_mul_cancel_left hc0 hctop]
    _ = (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal w * ENNReal.ofReal c) := by
      rw [mul_comm (ENNReal.ofReal c)]
    _ ≤ (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal w * liminf I atTop) := by
      gcongr

/-- An almost-everywhere detector lower bound for the bad event yields the pointwise
norm-weighted domination needed by Fatou.  The exceptional set is where the separate
degenerate-critical-point null-set proof enters. -/
theorem weightedSmallHessianIntegrand_le_detector_liminf_ae
    {n D q : ℕ} {eps c : ℝ} (hc : 0 < c)
    (I : Form n D → ℕ → ENNReal)
    (hdetect : ∀ᵐ G ∂(law n D),
      SmallCriticalHessian G eps →
        ENNReal.ofReal c ≤ liminf (fun j ↦ I G j) atTop) :
    (fun G : Form n D ↦
        ENNReal.ofReal (weightedSmallHessianIntegrand n D q eps G)) ≤ᵐ[law n D]
      fun G ↦ (ENNReal.ofReal c)⁻¹ *
        liminf (fun j ↦ ENNReal.ofReal (G.bwNorm ^ q) * I G j) atTop := by
  filter_upwards [hdetect] with G hG
  classical
  by_cases hevent : SmallCriticalHessian G eps
  · simp only [weightedSmallHessianIntegrand, hevent, ite_true, mul_one]
    exact ofReal_weight_le_inv_mul_liminf_weighted_detector hc (hG hevent)
  · simp [weightedSmallHessianIntegrand, hevent]

/-- The concrete local detector interface.  `detector eps G j` will be the sum of the two
chart detectors at scale `detectorScale j`.  `detects` contains chart coverage plus removal
of degenerate critical points; `expected_weighted_le` contains Tonelli, frozen jets, and the
determinant-weighted scalar-shift estimate. -/
structure HasLocalWeightedDetectorEstimate (n D q : ℕ) where
  c : ℝ
  C : ℝ
  eps0 : ℝ
  c_pos : 0 < c
  C_pos : 0 < C
  eps0_pos : 0 < eps0
  detector : ℝ → Form n D → ℕ → ENNReal
  measurable_weighted : ∀ eps j, Measurable
    (fun G : Form n D ↦ ENNReal.ofReal (G.bwNorm ^ q) * detector eps G j)
  detects : ∀ eps, 0 < eps → eps ≤ eps0 →
    ∀ᵐ G ∂(law n D), SmallCriticalHessian G eps →
      ENNReal.ofReal c ≤ liminf (fun j ↦ detector eps G j) atTop
  expected_weighted_le : ∀ eps, 0 < eps → eps ≤ eps0 → ∀ j,
    ∫⁻ G, ENNReal.ofReal (G.bwNorm ^ q) * detector eps G j ∂(law n D) ≤
      ENNReal.ofReal (C * eps ^ 2)

/-- A local weighted detector estimate proves the local quadratic small-Hessian tail. -/
theorem HasLocalWeightedDetectorEstimate.toLocalLIntegralWeightedSmallHessianTail
    {n D q : ℕ} (h : HasLocalWeightedDetectorEstimate n D q) :
    HasLocalLIntegralWeightedSmallHessianTail n D q := by
  refine ⟨h.C / h.c, h.eps0, div_pos h.C_pos h.c_pos, h.eps0_pos, ?_⟩
  intro eps heps heps0
  calc
    ∫⁻ G : Form n D,
        ENNReal.ofReal (weightedSmallHessianIntegrand n D q eps G) ∂(law n D)
        ≤ (ENNReal.ofReal h.c)⁻¹ * ENNReal.ofReal (h.C * eps ^ 2) :=
      lintegral_le_inv_mul_of_ae_le_inv_mul_liminf_of_uniform_bound
        (h.measurable_weighted eps)
        (weightedSmallHessianIntegrand_le_detector_liminf_ae h.c_pos
          (h.detector eps) (h.detects eps heps heps0))
        (h.expected_weighted_le eps heps heps0)
    _ = ENNReal.ofReal ((h.C / h.c) * eps ^ 2) := by
      rw [← ENNReal.ofReal_inv_of_pos h.c_pos]
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr h.c_pos.le)]
      congr 1
      field_simp

/-- The local detector estimate also supplies the global tail contract after the already
proved radius-moment globalization step. -/
theorem HasLocalWeightedDetectorEstimate.toLIntegralWeightedSmallHessianTail
    {n D q : ℕ} (h : HasLocalWeightedDetectorEstimate n D q) :
    HasLIntegralWeightedSmallHessianTail n D q :=
  hasLIntegralWeightedSmallHessianTail_of_local
    h.toLocalLIntegralWeightedSmallHessianTail

/-- Exactly the two weighted detector estimates used by exponent-five normalization. -/
def HasRequiredLocalWeightedDetectorEstimates (n D : ℕ) : Prop :=
  Nonempty (HasLocalWeightedDetectorEstimate n D 0) ∧
    Nonempty (HasLocalWeightedDetectorEstimate n D 4)

theorem hasRequiredLocalLIntegralSmallHessianTails_of_detectorEstimates
    {n D : ℕ} (h : HasRequiredLocalWeightedDetectorEstimates n D) :
    HasRequiredLocalLIntegralSmallHessianTails n D :=
by
  obtain ⟨hzero⟩ := h.1
  obtain ⟨hfour⟩ := h.2
  exact ⟨hzero.toLocalLIntegralWeightedSmallHessianTail,
    hfour.toLocalLIntegralWeightedSmallHessianTail⟩

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
