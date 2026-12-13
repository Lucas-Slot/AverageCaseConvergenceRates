import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.CommonHeight

/-! Separating a bounded severe contribution from the planar superlevel
integral. No measurability of the witness paths or of their selection is needed. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem terminal_height_mean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {S : Set Ω} (hS : MeasurableSet S) (Y : Ω → ℝ) (hY : Measurable Y)
    {e M : ℝ} (he : 0 ≤ e) (hM : 0 ≤ M) (hcap : ∀ x ∈ S, Y x ≤ e+M)
    (V : Set Ω) (P : ℝ → Set Ω)
    (hsplit : ∀ t > 0, {x | x ∈ S ∧ e+t < Y x} ⊆ V ∪ P t) :
    ∫⁻ x in S, ENNReal.ofReal (Y x) ∂μ ≤ ENNReal.ofReal e +
      ENNReal.ofReal M * μ V + ∫⁻ t in Ioo (0:ℝ) M, μ (P t) := by
  let H (x : Ω) := max (Y x-e) 0
  have hm : Measurable H := (hY.sub measurable_const).max measurable_const
  have hpos : 0 ≤ H := fun _ ↦ le_max_right ..
  have hbound : ∫⁻ x in S, ENNReal.ofReal (Y x) ∂μ ≤ ENNReal.ofReal e +
      ∫⁻ x in S, ENNReal.ofReal (H x) ∂μ := by
    calc _ ≤ ∫⁻ x in S, (ENNReal.ofReal e + ENNReal.ofReal (H x)) ∂μ := by
              apply lintegral_mono
              intro x
              change ENNReal.ofReal (Y x) ≤ ENNReal.ofReal e+ENNReal.ofReal (H x)
              rw [← ENNReal.ofReal_add he (hpos x)]
              exact ENNReal.ofReal_le_ofReal (by have := le_max_left (Y x-e) 0; dsimp [H]; linarith)
         _ = _ + ∫⁻ x in S, ENNReal.ofReal (H x) ∂μ := lintegral_add_left measurable_const _
         _ ≤ _ := by
              apply add_le_add_left
              rw [lintegral_const,Measure.restrict_apply_univ]
              exact mul_le_of_le_one_right' (prob_le_one)
  have hc : ∫⁻ x in S, ENNReal.ofReal (H x) ∂μ ≤ ENNReal.ofReal M * μ V +
      ∫⁻ t in Ioo (0:ℝ) M, μ (P t) := by
    rw [lintegral_eq_lintegral_meas_lt (μ.restrict S) (ae_of_all _ hpos) hm.aemeasurable]
    let E (t : ℝ) := (μ.restrict S) {x | t < H x}
    have hE (t : ℝ) (ht : 0 < t) (hMt : M ≤ t) : E t=0 := by
      rw [show E t=μ ({x | t < H x} ∩ S) from Measure.restrict_apply (measurableSet_lt measurable_const hm)]
      rw [show {x | t < H x} ∩ S = ∅ by
        apply eq_empty_iff_forall_notMem.mpr
        rintro x ⟨hx,hxS⟩
        exact hx.not_ge (max_le (by linarith [hcap x hxS]) ht.le),measure_empty]
    have hE' (t : ℝ) (ht : 0 < t) : E t ≤ μ V + μ (P t) := by
      rw [show E t=μ ({x | t < H x} ∩ S) from Measure.restrict_apply (measurableSet_lt measurable_const hm)]
      apply le_trans _ (measure_union_le ..)
      apply measure_mono
      rintro x ⟨hx,hxS⟩
      apply hsplit t ht
      refine ⟨hxS,?_⟩
      have hh := (lt_max_iff.mp hx).resolve_right (not_lt.mpr ht.le)
      linarith
    change ∫⁻ t in Ioi (0:ℝ), E t ≤ _
    calc _ = ∫⁻ t in Ioi (0:ℝ), (Ioo 0 M).indicator E t := by
              apply lintegral_congr_ae
              filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
              by_cases htM : t < M
              · rw [indicator_of_mem (show t ∈ Ioo (0:ℝ) M from ⟨ht,htM⟩)]
              · rw [indicator_of_notMem (show t ∉ Ioo (0:ℝ) M from fun h ↦ htM h.2),hE t ht (le_of_not_gt htM)]
         _ = ∫⁻ t in Ioo (0:ℝ) M, E t := by
              rw [lintegral_indicator measurableSet_Ioo,Measure.restrict_restrict measurableSet_Ioo,inter_eq_left.mpr Ioo_subset_Ioi_self]
         _ ≤ ∫⁻ t in Ioo (0:ℝ) M, (μ V + μ (P t)) := by
              apply lintegral_mono_ae
              filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
              exact hE' t ht.1
         _ = _ := by
              rw [lintegral_add_left measurable_const,lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioo,sub_zero,mul_comm]
  exact hbound.trans ((add_le_add le_rfl hc).trans_eq (add_assoc ..).symm)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
