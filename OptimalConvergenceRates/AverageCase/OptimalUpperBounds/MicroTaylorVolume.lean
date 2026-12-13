import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.MicroTaylorCoordinates

/-! The inverse volume factor for the three quadratic and four cubic
micro-coefficients is (L^{10}). The five quartic coefficients are
unchanged by the fourth-order normalization. -/

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem microTaylorBlocks_measurable (L : ℝ) : Measurable (microTaylorBlocks L) := by
  unfold microTaylorBlocks
  fun_prop

theorem microTaylorBlocks_map {L : ℝ} (hL : 0 < L) :
    volume.map (microTaylorBlocks L) = ENNReal.ofReal (L^10) • (volume : Measure BinaryJetBlocks) := by
  let A (q : Fin 3 → ℝ) := (L^2)⁻¹ • q
  let B (c : Fin 4 → ℝ) := L⁻¹ • c
  have ha : Measurable A := by dsimp [A]; fun_prop
  have hb : Measurable B := by dsimp [B]; fun_prop
  have hA : volume.map A=ENNReal.ofReal (L^6) • volume := by
    rw [show A=fun q : Fin 3 → ℝ ↦ (L^2)⁻¹ • q from rfl,Measure.map_addHaar_smul volume (by positivity)]
    simp only [Module.finrank_pi, Fintype.card_fin,inv_pow,inv_inv]
    rw [abs_of_pos (by positivity)]
    congr 2; ring
  have hB : volume.map B=ENNReal.ofReal (L^4) • volume := by
    rw [show B=fun q : Fin 4 → ℝ ↦ L⁻¹ • q from rfl,Measure.map_addHaar_smul volume (by positivity)]
    simp only [Module.finrank_pi, Fintype.card_fin,inv_pow,inv_inv]
    rw [abs_of_pos (by positivity)]
  change (volume.prod (volume.prod volume)).map (Prod.map A (Prod.map B (id : (Fin 5 → ℝ) → _))) = _
  rw [←Measure.map_prod_map _ _ ha (hb.prodMap measurable_id),←Measure.map_prod_map _ _ hb measurable_id,
    Measure.map_id,hA,hB,Measure.prod_smul_left,Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,
    ←ENNReal.ofReal_mul (by positivity),show L^6*L^4=L^10 by ring]
  rfl

theorem micro_taylor_lintegral {L : ℝ} (hL : 0 < L) (w : BinaryJetBlocks → ℝ≥0∞) (hw : Measurable w) :
    (∫⁻ j : Fin 12 → ℝ, w (microTaylorBlocks L (binaryOutputEquiv j))) =
      ENNReal.ofReal (L^10)*(∫⁻ q, w q) := by
  rw [binaryOutputEquiv_preserving.lintegral_comp_emb binaryOutputEquiv.measurableEmbedding
    (fun q ↦ w (microTaylorBlocks L q)),←lintegral_map hw (microTaylorBlocks_measurable L),
    microTaylorBlocks_map hL,lintegral_smul_measure]
  rfl

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
