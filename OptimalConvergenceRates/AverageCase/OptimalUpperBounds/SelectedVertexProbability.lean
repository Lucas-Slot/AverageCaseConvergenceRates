import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalJetProbability
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.CenteredJetVolume
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SeparatedShellMean

/-! Probability of a selected vertex, from the bounds for measurable windows
at fixed centers. Each realization may have its own center and its own witnesses. -/

noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem selected_vertex_mass {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (S : Set Ω) (E : Set (Ω × (Fin 2 → ℝ))) (hE : MeasurableSet E) {ε : ℝ} (hε : 0 < ε)
    (hthick : ∀ F ∈ S, ∃ d : Fin 2 → ℝ, closedBall d ε ⊆ Prod.mk F ⁻¹' E)
    {B : ℝ≥0∞} (hwindow : (μ.prod volume) E ≤ ENNReal.ofReal ((2*ε)^2)*B) : μ S ≤ B := by
  let w := ENNReal.ofReal ((2*ε)^2)
  have hw : w ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hw' : w ≠ ⊤ := ENNReal.ofReal_ne_top
  have ha := outer_thickened_event_le μ volume (fun _ : Fin 1 ↦ w⁻¹) (fun _ ↦ E) (fun _ ↦ hE) S (by
    intro F hF
    obtain ⟨d,hd⟩ := hthick F hF
    have H := measure_mono (μ := volume) hd
    rw [Real.volume_pi_closedBall _ hε.le,Fintype.card_fin] at H
    change w ≤ volume (Prod.mk F ⁻¹' E) at H
    simpa only [Fin.sum_univ_one,ENNReal.inv_mul_cancel hw hw'] using
      (mul_le_mul_of_nonneg_left H (bot_le : 0 ≤ w⁻¹)))
  simp only [Fin.sum_univ_one] at ha
  exact ha.trans ((mul_le_mul_of_nonneg_left hwindow (bot_le : 0 ≤ w⁻¹)).trans_eq (by
    change w⁻¹*(w*B) = B
    rw [←mul_assoc,ENNReal.inv_mul_cancel hw hw',one_mul]))

theorem physical_selected_vertex_probability (h d : ℕ) (hd : 4 ≤ 2*d) {c δ R t J M L P₀ : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (ht : 0 < t) (hJ : 0 ≤ J) (hM : 0 ≤ M) (hP : 0 ≤ P₀) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)}, ‖frameParameters p U‖ ≤ L →
      ∀ {B H Q V : ℝ} (S : Set (Form ((3+h)+1) (2*d)))
        (E : Set (((Fin 12 → ℝ) × (binaryComplement hd (softFlagEmbedding h) → ℝ)) × (Fin 2 → ℝ))),
        MeasurableSet E → ∀ {ε : ℝ}, 0 < ε →
        (∀ F ∈ S, ∃ x : Fin 2 → ℝ, closedBall x ε ⊆ Prod.mk (binaryFiberJet hd p U F) ⁻¹' E) →
        ∀ (A : (Fin 2 → ℝ) → (binaryComplement hd (softFlagEmbedding h) → ℝ) → ℝ≥0∞) (K : ℝ≥0∞),
        (∀ z y, HasStoppedJetWindow hd p U y hδ c B R t H J M Q V P₀ η
          ((fun u ↦ ((u,y),z)) ⁻¹' E) (A z y)) →
        (∫⁻ z, ∫⁻ y, A z y) ≤ ENNReal.ofReal ((2*ε)^2)*K →
        law ((3+h)+1) (2*d) S ≤ ENNReal.ofReal C*K := by
  obtain ⟨η,C,hη,hC,hfixed⟩ := physical_jet_probability (L := L) (c := c) h d hd hδ hR ht hJ hM hP
  refine ⟨η,C,hη,hC,?_⟩
  intro p U hp B H Q V S E hE ε hε hthick A K hwin hcost
  let μ := law ((3+h)+1) (2*d)
  let f := binaryFiberJet hd p U
  have hf : Measurable f := (splitBinaryJet hd (softFlagEmbedding h)).measurable.comp
    (fullTaylorCoordinates p U).toLinearMap.continuous_of_finiteDimensional.measurable
  let D := (fun z : Form ((3+h)+1) (2*d) × (Fin 2 → ℝ) ↦ (f z.1,z.2)) ⁻¹' E
  have hD : MeasurableSet D := hE.preimage ((hf.comp measurable_fst).prodMk measurable_snd)
  apply selected_vertex_mass μ S D hD hε hthick
  rw [Measure.prod_apply_symm hD]
  calc _ ≤ ∫⁻ z, ENNReal.ofReal C * ∫⁻ y, A z y := by
            apply lintegral_mono
            intro z
            exact hfixed hp ((fun u ↦ (u,z)) ⁻¹' E) (measurable_prodMk_right hE) (A z) (hwin z)
       _ = ENNReal.ofReal C*(∫⁻ z, ∫⁻ y, A z y) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
       _ ≤ ENNReal.ofReal C*(ENNReal.ofReal ((2*ε)^2)*K) := mul_le_mul_of_nonneg_left hcost bot_le
       _ = _ := mul_left_comm ..

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
