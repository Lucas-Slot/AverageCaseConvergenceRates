import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TiltJetSlices

/-! The measurable nonlinear support obtained by integrating the slopes first.
Deleting fibers of zero slope area preserves the Gaussian mass. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def positiveSlopeSupport {Y : Type*} (E : Set (TiltPlane × Y)) : Set Y :=
  {y | 0 < volume ((fun v : TiltPlane ↦ (v,y)) ⁻¹' E)}

theorem measurableSet_positiveSlopeSupport {Y : Type*} [MeasurableSpace Y]
    {E : Set (TiltPlane × Y)} (hE : MeasurableSet E) : MeasurableSet (positiveSlopeSupport E) :=
  measurableSet_lt measurable_const (measurable_measure_prodMk_right hE)

theorem volume_outside_slope_support {Y : Type*} [MeasureSpace Y] [SFinite (volume : Measure Y)]
    {E : Set (TiltPlane × Y)} (hE : MeasurableSet E) :
    volume (E \ (Prod.snd ⁻¹' positiveSlopeSupport E)) = 0 := by
  let N := E \ (Prod.snd ⁻¹' positiveSlopeSupport E)
  have hN : MeasurableSet N := hE.diff (measurable_snd (measurableSet_positiveSlopeSupport hE))
  have hz (y : Y) : volume ((fun v : TiltPlane ↦ (v,y)) ⁻¹' N) = 0 := by
    by_cases hy : y ∈ positiveSlopeSupport E
    · have he : (fun v : TiltPlane ↦ (v,y)) ⁻¹' N = ∅ :=
        eq_empty_iff_forall_notMem.mpr (fun _ hv ↦ hv.2 hy)
      rw [he,measure_empty]
    · apply le_antisymm _ bot_le
      exact (measure_mono (fun _ hv ↦ hv.1 : (fun v : TiltPlane ↦ (v,y)) ⁻¹' N ⊆
        (fun v : TiltPlane ↦ (v,y)) ⁻¹' E)).trans (le_of_not_gt hy)
  change (volume.prod volume) N = 0
  rw [Measure.prod_apply_symm hN]
  simp [hz]

theorem mass_restrict_slope_support {Ω Y : Type*} [MeasurableSpace Ω] [MeasureSpace Y] [SFinite (volume : Measure Y)]
    (μ : Measure Ω) (f : Ω → TiltPlane × Y)
    (hnull : ∀ N, MeasurableSet N → volume N = 0 → μ (f ⁻¹' N) = 0)
    {E : Set (TiltPlane × Y)} (hE : MeasurableSet E) :
    μ (f ⁻¹' E) = μ (f ⁻¹' (E ∩ (Prod.snd ⁻¹' positiveSlopeSupport E))) := by
  let V : Set (TiltPlane × Y) := Prod.snd ⁻¹' positiveSlopeSupport E
  have hn := hnull (E \ V) (hE.diff (measurable_snd (measurableSet_positiveSlopeSupport hE))) (volume_outside_slope_support hE)
  apply le_antisymm _ (measure_mono (preimage_mono inter_subset_left))
  calc _ ≤ μ ((f ⁻¹' (E ∩ V)) ∪ (f ⁻¹' (E \ V))) := by
            apply measure_mono
            intro x hx
            by_cases hv : f x ∈ V
            · exact Or.inl ⟨hx,hv⟩
            · exact Or.inr ⟨hx,hv⟩
       _ ≤ μ (f ⁻¹' (E ∩ V)) + μ (f ⁻¹' (E \ V)) := measure_union_le .. 
       _ = _ := by rw [hn,add_zero]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
