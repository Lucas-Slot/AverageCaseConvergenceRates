import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SeparatedPlanarFailures
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.CommonHeight

/-! Passing from fixed-frame height means to actual separated planar failure
events. The latter can use existentially chosen charts and stationary paths. -/

noncomputable section
open Set MeasureTheory Finset
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem outer_thickened_event_le {Ω T I : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    [Fintype I] (μ : Measure Ω) (ν : Measure T) [SFinite ν] (c : I → ℝ≥0∞)
    (E : I → Set (Ω × T)) (hE : ∀ i, MeasurableSet (E i)) (S : Set Ω)
    (hthick : ∀ ω ∈ S, 1 ≤ ∑ i, c i * ν (Prod.mk ω ⁻¹' E i)) :
    μ S ≤ ∑ i, c i * (μ.prod ν) (E i) := by
  let W := {ω | 1 ≤ ∑ i, c i * ν (Prod.mk ω ⁻¹' E i)}
  have hm : MeasurableSet W := measurableSet_le measurable_const
    (Finset.measurable_fun_sum _ (fun i _ ↦ (measurable_measure_prodMk_left (hE i)).const_mul _))
  exact (measure_mono hthick).trans (thickened_event_le μ ν c hm E hE (fun _ hw ↦ hw))

theorem separated_height_of_fixed_flags {n d : ℕ} {Θ I : Type*} [MeasurableSpace Θ] [Fintype I]
    (ν : Measure Θ) [SFinite ν] (c : I → ℝ≥0∞)
    {K c₀ B r R V S D : ℝ} {N : ℕ} (H : I → Form (n+1) (2*d) × Θ → ℝ)
    (hm : ∀ i, Measurable (H i)) (hn : ∀ i z, 0 ≤ H i z)
    (hthick : ∀ t ∈ Ioo (0:ℝ) (D*r^4), ∀ G ∈ separatedPlanarFailureEvent K c₀ B r R t V S N,
      1 ≤ ∑ i, c i * ν {θ | t < H i (G,θ)}) :
    let μ := law (n+1) (2*d)
    (∫⁻ t in Ioo (0:ℝ) (D*r^4), μ (separatedPlanarFailureEvent K c₀ B r R t V S N)) ≤
      ∑ i, c i * ∫⁻ θ, ∫⁻ G, ENNReal.ofReal (H i (G,θ)) ∂μ ∂ν := by
  intro μ
  let W (i : I) (t : ℝ) := {z | t < H i z}
  have hw (i t) : MeasurableSet (W i t) := measurableSet_lt measurable_const (hm i)
  have hmass (i : I) : Measurable (fun t ↦ (μ.prod ν) (W i t)) := by
    apply Antitone.measurable
    intro x y hxy
    exact measure_mono (fun _ h ↦ lt_of_le_of_lt hxy h)
  calc _ ≤ ∫⁻ t in Ioo (0:ℝ) (D*r^4), ∑ i, c i*(μ.prod ν) (W i t) := by
         apply lintegral_mono_ae
         filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
         exact outer_thickened_event_le μ ν c (fun i ↦ W i t) (fun i ↦ hw i t) _ (hthick t ht)
       _ ≤ ∫⁻ t in Ioi (0:ℝ), ∑ i, c i*(μ.prod ν) (W i t) :=
         lintegral_mono_set (fun _ ht ↦ ht.1)
       _ = _ := by
         rw [lintegral_finsetSum _ (fun i _ ↦ (hmass i).const_mul _)]
         apply sum_congr rfl
         intro i _
         rw [lintegral_const_mul _ (hmass i),← lintegral_eq_lintegral_meas_lt (μ.prod ν)
           (ae_of_all _ (hn i)) (hm i).aemeasurable,lintegral_prod_symm]
         exact (ENNReal.measurable_ofReal.comp (hm i)).aemeasurable

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
