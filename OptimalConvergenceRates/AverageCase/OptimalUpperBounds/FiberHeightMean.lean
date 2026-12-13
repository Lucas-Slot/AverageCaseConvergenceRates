import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-! Superlevel sets of a nonnegative extended height recover its integral.
The formula also covers heights and fiber volumes that can be infinite. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem fiber_height_layers {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (f : X → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂μ) = ∫⁻ t in Ioi (0 : ℝ), μ {x | ENNReal.ofReal t < f x} := by
  let V : Set (X × ℝ) := {z | ENNReal.ofReal z.2 < f z.1}
  have hV : MeasurableSet V := measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hf.comp measurable_fst)
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  have hleft (x : X) : ν ((fun t ↦ (x,t)) ⁻¹' V) = f x := by
    have hpre : MeasurableSet ((fun t : ℝ ↦ (x,t)) ⁻¹' V) := hV.preimage (measurable_const.prodMk measurable_id)
    rw [show ν = (volume : Measure ℝ).restrict (Ioi 0) from rfl,Measure.restrict_apply hpre]
    by_cases h : f x = ⊤
    · simpa only [V,preimage_setOf_eq,h,ENNReal.ofReal_lt_top,setOf_true,univ_inter,Real.volume_Ioi]
    · have he : (fun t ↦ (x,t)) ⁻¹' V ∩ Ioi 0 = Ioo 0 (f x).toReal := by
        ext t
        exact ⟨fun h' ↦ ⟨h'.2,(ENNReal.ofReal_lt_iff_lt_toReal h'.2.le h).mp h'.1⟩,
          fun h' ↦ ⟨(ENNReal.ofReal_lt_iff_lt_toReal h'.1.le h).mpr h'.2,h'.1⟩⟩
      rw [he,Real.volume_Ioo,sub_zero,ENNReal.ofReal_toReal h]
  calc _ = (μ.prod ν) V := by rw [Measure.prod_apply hV]; simp_rw [hleft]
       _ = _ := Measure.prod_apply_symm hV

theorem fiber_height_comparison {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (f : X → ℝ≥0∞) (g : Y → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g)
    (J : ℝ≥0∞) (hJ : J ≠ ⊤)
    (h : ∀ t : ℝ, 0 < t → μ {x | ENNReal.ofReal t < f x} ≤ J * ν {y | ENNReal.ofReal t < g y}) :
    (∫⁻ x, f x ∂μ) ≤ J * ∫⁻ y, g y ∂ν := by
  rw [fiber_height_layers μ f hf,fiber_height_layers ν g hg,←lintegral_const_mul' _ _ hJ]
  exact lintegral_mono_ae ((ae_restrict_mem (μ := volume) measurableSet_Ioi).mono h)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
