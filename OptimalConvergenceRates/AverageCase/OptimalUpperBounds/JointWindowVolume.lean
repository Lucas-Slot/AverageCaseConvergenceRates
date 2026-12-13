import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FiberHeightMean
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PositiveSlopeSupport

/-! A joint window may have a different slope area at each higher jet.
The superlevel sets of the actual slope area allow that dependence to pass
through the projected higher-jet estimate. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem positiveSlopeSupport_cut {Z : Type*} (E : Set (TiltPlane × Z)) (T : Set Z)
    (hT : T ⊆ positiveSlopeSupport E) :
    positiveSlopeSupport (E ∩ (Prod.snd ⁻¹' T)) = T := by
  ext z
  change 0 < volume ((fun v : TiltPlane ↦ (v,z)) ⁻¹' (E ∩ (Prod.snd ⁻¹' T))) ↔ z ∈ T
  by_cases hz : z ∈ T
  · have he : (fun v : TiltPlane ↦ (v,z)) ⁻¹' (E ∩ (Prod.snd ⁻¹' T)) = (fun v ↦ (v,z)) ⁻¹' E :=
      Set.ext fun _ ↦ ⟨fun h ↦ h.1,fun h ↦ ⟨h,hz⟩⟩
    rw [he]; exact iff_of_true (hT hz) hz
  · have he : (fun v : TiltPlane ↦ (v,z)) ⁻¹' (E ∩ (Prod.snd ⁻¹' T)) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ hv ↦ hz hv.2
    simp [he,hz]

theorem joint_window_of_fiber_tails {Z Q G : Type*} [MeasureSpace Z] [MeasureSpace Q] [MeasureSpace G]
    [SFinite (volume : Measure Z)] [SFinite (volume : Measure Q)] [SFinite (volume : Measure G)]
    {E : Set (TiltPlane × Z)} {W : Set (Q × G)} (hE : MeasurableSet E) (hW : MeasurableSet W)
    (k J : ℝ≥0∞) (hk : k ≠ ⊤) (hJ : J ≠ ⊤)
    (h : ∀ t : ℝ, 0 < t →
      volume {z | ENNReal.ofReal t < volume ((fun v : TiltPlane ↦ (v,z)) ⁻¹' E)} ≤
        J*volume {q | ENNReal.ofReal t < k*volume ((fun g : G ↦ (q,g)) ⁻¹' W)}) :
    volume E ≤ J*(k*volume W) := by
  let f (z : Z) := volume ((fun v : TiltPlane ↦ (v,z)) ⁻¹' E)
  let g (q : Q) := volume ((fun v : G ↦ (q,v)) ⁻¹' W)
  have hf : Measurable f := measurable_measure_prodMk_right hE
  have hg : Measurable g := measurable_measure_prodMk_left hW
  have hh := fiber_height_comparison volume volume f (fun q ↦ k*g q) hf (hg.const_mul _) J hJ h
  change (volume.prod volume) E ≤ J*(k*(volume.prod volume) W)
  rw [Measure.prod_apply_symm hE,Measure.prod_apply hW]
  rw [lintegral_const_mul' _ _ hk] at hh
  exact hh

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
