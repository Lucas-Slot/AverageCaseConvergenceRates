import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledRealWindowHeight

/-! The fourteen Taylor rows at a fixed point of the horizontal restart grid.
The Hessian and cubic boxes on the outer chart gain ten powers of the restart
length. The two measured slopes already use the inner coordinates. -/

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def horizontalRestartRows (ℓ D : ℝ) : Set (Fin 12 → ℝ) :=
  (fun q ↦ microTaylorBlocks ℓ (binaryOutputEquiv q)) ⁻¹'
    (rectangularBox (fun _ : Fin 3 ↦ D) ×ˢ
      rectangularBox (fun _ : Fin 4 ↦ D) ×ˢ rectangularBox (fun _ : Fin 5 ↦ D))

theorem measurableSet_horizontalRestartRows (ℓ D : ℝ) : MeasurableSet (horizontalRestartRows ℓ D) :=
  (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)).preimage
    ((microTaylorBlocks_measurable ℓ).comp binaryOutputEquiv.measurable)

theorem volume_horizontalRestartRows {ℓ D : ℝ} (hℓ : 0 < ℓ) (hD : 0 ≤ D) :
    volume (horizontalRestartRows ℓ D) = ENNReal.ofReal (ℓ^10 * (2*D)^12) := by
  let W : Set BinaryJetBlocks := rectangularBox (fun _ : Fin 3 ↦ D) ×ˢ
    rectangularBox (fun _ : Fin 4 ↦ D) ×ˢ rectangularBox (fun _ : Fin 5 ↦ D)
  have hW : MeasurableSet W := measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)
  have hmap := binaryOutputEquiv_preserving.measure_preimage
    ((hW.preimage (microTaylorBlocks_measurable ℓ)).nullMeasurableSet)
  change volume (binaryOutputEquiv ⁻¹' (microTaylorBlocks ℓ ⁻¹' W)) = _
  rw [hmap, ← Measure.map_apply (microTaylorBlocks_measurable ℓ) hW, microTaylorBlocks_map hℓ,
    Measure.smul_apply, smul_eq_mul]
  dsimp only [W]
  rw [Measure.volume_eq_prod,Measure.prod_prod,Measure.volume_eq_prod,Measure.prod_prod,
    volume_rectangularBox _ (fun _ ↦ hD),volume_rectangularBox _ (fun _ ↦ hD),
    volume_rectangularBox _ (fun _ ↦ hD)]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  repeat rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

private theorem restart_box_of_norm {k : ℕ} {u : Fin k → ℝ} {D : ℝ} (hu : ‖u‖ ≤ D) :
    u ∈ rectangularBox (fun _ ↦ D) := by
  have hh (i : Fin k) := abs_le.mp ((norm_le_pi_norm u i).trans hu)
  exact ⟨fun i ↦ (hh i).1,fun i ↦ (hh i).2⟩

theorem SampledPlanarResidual.horizontal_restart_observation {h d : ℕ} (hd : 4 ≤ 2*d)
    {a δ c B R t H J M Q V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
    {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)}
    {P : StoppingInput (3+h)} (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
    {j ℓ A e D : ℝ} (hj : 0 < j) (hℓ : 0 < ℓ) (x y : Fin 2 → ℝ)
    (hx : P.r/(a*j)*(1+j+|e|)*‖x+ℓ • y‖ < t)
    (E : Set (slopeJetRemainder hd (softFlagEmbedding h) → ℝ))
    (hE : (slopeNonlinearBlocks hd p U F).2 ∈ E) :
    let f := microProfile (realChartValue (S.signedProfile P.threshold_pos hj A e)) x ℓ
    (∀ k ≤ 4, ‖iteratedFDeriv ℝ k f y‖ ≤ D) →
    S.signedWellObservation hd hj A e ℓ x y ∈
      (E ×ˢ horizontalRestartRows ℓ D) ×ˢ rectangularBox (fun _ : Fin 2 ↦ D) := by
  intro f hlow
  have ho := S.signedWellObservation_output hd hj A e hℓ x y hx
  let rows (v : MixedWellOutput h hd) : BinaryJetBlocks :=
    (v.2.2.1.2.2.1,v.2.2.1.2.1,v.2.1)
  have he := congrArg rows ho
  change microTaylorBlocks ℓ (binaryOutputEquiv (S.signedWellObservation hd hj A e ℓ x y).1.2) =
    binaryOutputEquiv (fun i ↦ binaryTaylorRow i f y) at he
  refine ⟨⟨hE,?_⟩,?_⟩
  · change microTaylorBlocks ℓ (binaryOutputEquiv (S.signedWellObservation hd hj A e ℓ x y).1.2) ∈
        (rectangularBox (fun _ : Fin 3 ↦ D) ×ˢ
          rectangularBox (fun _ : Fin 4 ↦ D) ×ˢ rectangularBox (fun _ : Fin 5 ↦ D))
    rw [he,vertex_output_rows]
    have hb (k : ℕ) (hk : k ≤ 4) :
        ‖vertexJets f (Pi.single 0 1) (Pi.single 1 1) k y‖ ≤ D :=
      (vertexRows_norm (by simp [Pi.norm_single]) (by simp [Pi.norm_single]) _).trans (hlow k hk)
    exact ⟨restart_box_of_norm (hb 2 (by decide)),restart_box_of_norm (hb 3 (by decide)),
      restart_box_of_norm (hb 4 (by decide))⟩
  · have h₁ : ‖fderiv ℝ f y‖ ≤ D := by
      rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
      exact hlow 1 (by decide)
    apply restart_box_of_norm
    apply (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h₁)).mpr
    intro i
    exact ((fderiv ℝ f y).le_opNorm (Pi.single i 1)).trans
      (by simpa [Pi.norm_single] using h₁)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
