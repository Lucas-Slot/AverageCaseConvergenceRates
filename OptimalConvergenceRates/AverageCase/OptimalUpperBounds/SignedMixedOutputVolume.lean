import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.MixedComplementFlagVolume
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedSelectedHeightMean
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.MicroTaylorVolume
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealWellSliceMean

/-! Reordering the signed measured outputs for Fubini. The fixed complement
and measured quartic are outer variables. The original two mixed coordinates
can then be integrated at the exact direction determined by that quartic. -/

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

abbrev MixedWellOutput (h : ℕ) {d : ℕ} (hd : 4 ≤ 2*d) :=
  (VerticalFlagComplement h hd → ℝ) × (Fin 5 → ℝ) × RealWellSlice × (Fin 2 → ℝ)

private abbrev SplitWellOutput (h : ℕ) {d : ℕ} (hd : 4 ≤ 2*d) :=
  (Fin 2 → ℝ) × ((((Fin 2 → ℝ) × (VerticalFlagComplement h hd → ℝ)) × BinaryJetBlocks) × (Fin 2 → ℝ))

private def orderWellOutput {h d : ℕ} {hd : 4 ≤ 2*d} (z : SplitWellOutput h hd) : MixedWellOutput h hd :=
  let m := z.2.1.1
  let q := z.2.1.2
  (m.2,q.2.2,(z.1,q.2.1,q.1,z.2.2),m.1)

private theorem orderWellOutput_preserving (h d : ℕ) (hd : 4 ≤ 2*d) :
    MeasurePreserving (orderWellOutput (h := h) (hd := hd)) volume volume := by
  let h0 := MeasurePreserving.id (volume : Measure (SplitWellOutput h hd))
  have h1 := ((MeasurePreserving.id volume).prod volume_preserving_prodAssoc).comp h0
  have h2 := ((MeasurePreserving.id volume).prod volume_preserving_prodAssoc).comp h1
  have h3 := (volume_preserving_prodAssoc.symm _).comp h2
  have h4 := (Measure.measurePreserving_swap (μ := volume) (ν := volume)).comp h3
  have h5 := volume_preserving_prodAssoc.comp h4
  have h6 := ((MeasurePreserving.id volume).prod (((Measure.measurePreserving_swap (μ := volume) (ν := volume)).prod (MeasurePreserving.id volume)).prod (MeasurePreserving.id volume))).comp h5
  have h7 := ((MeasurePreserving.id volume).prod ((((Measure.measurePreserving_swap (μ := volume) (ν := volume)).prod (MeasurePreserving.id volume)).prod (MeasurePreserving.id volume)).prod (MeasurePreserving.id volume))).comp h6
  have h8 := ((MeasurePreserving.id volume).prod (volume_preserving_prodAssoc.prod (MeasurePreserving.id volume))).comp h7
  have h9 := ((MeasurePreserving.id volume).prod (volume_preserving_prodAssoc.prod (MeasurePreserving.id volume))).comp h8
  have h10 := ((MeasurePreserving.id volume).prod volume_preserving_prodAssoc).comp h9
  have h11 := ((MeasurePreserving.id volume).prod ((MeasurePreserving.id volume).prod (volume_preserving_prodAssoc.symm _))).comp h10
  have h12 := ((MeasurePreserving.id volume).prod ((MeasurePreserving.id volume).prod ((Measure.measurePreserving_swap (μ := volume) (ν := volume)).prod (MeasurePreserving.id volume)))).comp h11
  exact h12

private def splitWellOutput (h : ℕ) {d : ℕ} (hd : 4 ≤ 2*d) (L : ℝ) :
    (Fin 2 → ℝ) × SignedJointOutput h hd → SplitWellOutput h hd :=
  let m := splitMixedPair hd (softFlagEmbedding h) 1 (packedHardAxis h (middleHardIndex h)) (packedHardAxis_outside _)
  Prod.map id (Prod.map (Prod.map m (microTaylorBlocks L ∘ binaryOutputEquiv)) id)

def signedMixedOutput (h : ℕ) {d : ℕ} (hd : 4 ≤ 2*d) (L : ℝ) :
    (Fin 2 → ℝ) × SignedJointOutput h hd → MixedWellOutput h hd :=
  orderWellOutput ∘ splitWellOutput h hd L

theorem signed_mixed_output_map (h d : ℕ) (hd : 4 ≤ 2*d) {L : ℝ} (hL : 0 < L) :
    Measurable (signedMixedOutput h hd L) ∧
      volume.map (signedMixedOutput h hd L)=ENNReal.ofReal (L^10) • volume := by
  let A := splitMixedPair hd (softFlagEmbedding h) 1 (packedHardAxis h (middleHardIndex h)) (packedHardAxis_outside _)
  let B := microTaylorBlocks L ∘ binaryOutputEquiv
  have hb : Measurable B := (microTaylorBlocks_measurable L).comp binaryOutputEquiv.measurable
  have hB : volume.map B=ENNReal.ofReal (L^10) • volume := by
    rw [show B=microTaylorBlocks L ∘ binaryOutputEquiv from rfl,←Measure.map_map (microTaylorBlocks_measurable L)
      binaryOutputEquiv.measurable,binaryOutputEquiv_preserving.map_eq,microTaylorBlocks_map hL]
  have hA : volume.map A=volume := (splitMixedPair_preserving hd (softFlagEmbedding h) 1 _ _).map_eq
  have he : Measurable (splitWellOutput h hd L) := measurable_id.prodMap ((A.measurable.prodMap hb).prodMap measurable_id)
  have hor := orderWellOutput_preserving h d hd
  refine ⟨hor.measurable.comp he,?_⟩
  have hmap : volume.map (splitWellOutput h hd L)=ENNReal.ofReal (L^10) • volume := by
    change (volume.prod ((volume.prod volume).prod volume)).map (Prod.map id (Prod.map (Prod.map A B) id))=_
    rw [←Measure.map_prod_map _ _ measurable_id ((A.measurable.prodMap hb).prodMap measurable_id),
      ←Measure.map_prod_map _ _ (A.measurable.prodMap hb) measurable_id,←Measure.map_prod_map _ _ A.measurable hb,hA,hB,
      Measure.map_id,Measure.prod_smul_right,Measure.prod_smul_left,Measure.prod_smul_right]
    rfl
  rw [signedMixedOutput,←Measure.map_map hor.measurable he,hmap,Measure.map_smul,hor.map_eq]
  exact hor.measurable.aemeasurable

theorem signed_mixed_output_lintegral (h d : ℕ) (hd : 4 ≤ 2*d) {L : ℝ} (hL : 0 < L)
    (w : MixedWellOutput h hd → ℝ≥0∞) (hw : Measurable w) :
    (∫⁻ v, w (signedMixedOutput h hd L v)) =
      ENNReal.ofReal (L^10)*(∫⁻ b, ∫⁻ q, ∫⁻ z, ∫⁻ m, w (b,q,z,m)) := by
  obtain ⟨hm,hv⟩ := signed_mixed_output_map h d hd hL
  rw [←lintegral_map hw hm,hv,lintegral_smul_measure]
  congr 1
  rw [Measure.volume_eq_prod,lintegral_prod _ hw.aemeasurable]
  apply lintegral_congr
  intro b
  have hb : Measurable (fun y ↦ w (b,y)) := hw.comp measurable_prodMk_left
  rw [Measure.volume_eq_prod,lintegral_prod _ hb.aemeasurable]
  apply lintegral_congr
  intro q
  have hq : Measurable (fun y ↦ w (b,q,y)) := hb.comp measurable_prodMk_left
  exact lintegral_prod _ hq.aemeasurable

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
