import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Prod

/-! Common certificate heights from point-flag thickenings and their superlevel sets. -/

noncomputable section

open MeasureTheory Set Finset
open scoped ENNReal
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- A witness may meet several shells in its thickening. Each shell contributes its
own section measure times the inverse thickness for that shell. -/
theorem thickened_event_le {Ω T I : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    [Fintype I] (μ : Measure Ω) (ν : Measure T) [SFinite ν]
    (c : I → ℝ≥0∞) {S : Set Ω} (hS : MeasurableSet S) (E : I → Set (Ω × T))
    (hE : ∀ i, MeasurableSet (E i))
    (hthick : ∀ ω ∈ S, 1 ≤ ∑ i, c i * ν (Prod.mk ω ⁻¹' E i)) :
    μ S ≤ ∑ i, c i * (μ.prod ν) (E i) := by
  classical
  calc μ S = ∫⁻ ω, S.indicator (fun _ ↦ (1:ℝ≥0∞)) ω ∂μ := by simp [lintegral_indicator hS]
       _ ≤ ∫⁻ ω, ∑ i, c i * ν (Prod.mk ω ⁻¹' E i) ∂μ := by
         apply lintegral_mono
         intro ω
         by_cases h : ω ∈ S
         · simpa [h] using hthick ω h
         · simp [h]
       _ = _ := by
         rw [lintegral_finsetSum _ (fun i _ ↦ (measurable_measure_prodMk_left (hE i)).const_mul _)]
         apply sum_congr rfl
         intro i _
         rw [Measure.prod_apply (hE i), lintegral_const_mul _ (measurable_measure_prodMk_left (hE i))]

/-- Integrate the thickness inequality *before* estimating the common random height.
The result applies to measurable majorants and permits a change of shell within a thickening. -/
theorem commonHeight_mean_le {Ω T I : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    [Fintype I] (μ : Measure Ω) (ν : Measure T) [SFinite ν]
    (c : I → ℝ≥0∞) (H : Ω → ℝ) (h : I → Ω × T → ℝ)
    (hH : Measurable H) (hH₀ : 0 ≤ H) (hm : ∀ i, Measurable (h i)) (hp : ∀ i, 0 ≤ h i)
    (hthick : ∀ t > 0, ∀ ω, t < H ω →
       1 ≤ ∑ i, c i * ν {θ | t < h i (ω, θ)}) :
    ∫⁻ ω, ENNReal.ofReal (H ω) ∂μ ≤ ∑ i, c i * ∫⁻ z, ENNReal.ofReal (h i z) ∂μ.prod ν := by
  classical
  have hm' (i : I) : Measurable (fun t : ℝ ↦ (μ.prod ν) {z | t < h i z}) := by
    apply Antitone.measurable
    intro x y hxy
    exact measure_mono fun z hz ↦ lt_of_le_of_lt hxy hz
  rw [lintegral_eq_lintegral_meas_lt μ (ae_of_all _ hH₀) hH.aemeasurable]
  calc _ ≤ ∫⁻ t in Ioi (0:ℝ), ∑ i, c i * (μ.prod ν) {z | t < h i z} := by
         apply lintegral_mono_ae
         filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
         exact thickened_event_le μ ν c (measurableSet_lt measurable_const hH)
           (fun i ↦ {z | t < h i z}) (fun i ↦ measurableSet_lt measurable_const (hm i))
           (hthick t ht)
       _ = _ := by
         rw [lintegral_finsetSum _ (fun i _ ↦ (hm' i).const_mul _)]
         apply sum_congr rfl
         intro i _
         rw [lintegral_const_mul _ (hm' i), lintegral_eq_lintegral_meas_lt (μ.prod ν)
           (ae_of_all _ (hp i)) (hm i).aemeasurable]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
