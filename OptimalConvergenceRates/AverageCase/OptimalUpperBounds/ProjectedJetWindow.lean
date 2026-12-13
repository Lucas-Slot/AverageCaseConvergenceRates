import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ProjectedRawJetVolume

/-! Integration of the projected true-jet windows over the remaining physical
Taylor coefficients. The stopping representative can vary with those coefficients. -/

noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def HasProjectedJetWindow {h d : ℕ} (hd : 4 ≤ 2*d) (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h))
    (y : slopeJetRemainder hd (softFlagEmbedding h) → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (c B R t H J M Q V P₀ η : ℝ) (E : Set (Fin 12 → ℝ)) (budget : ℝ≥0∞) : Prop :=
  E.Nonempty →
    ∃ (F : Form ((3+h)+1) (2*d)) (P : StoppingInput (3+h)) (a : ℝ) (ha : 0 < a),
      (slopeNonlinearBlocks hd p U F).2 = y ∧ a ≤ 1 ∧ P.r/a ≤ η ∧
      Nonempty (SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V) ∧
      ∃ (T : ChartFrame 2) (m : ℝ) (x : Fin 2 → ℝ) (W : Set (Fin 12 → ℝ)), m ≠ 0 ∧ ‖x‖ ≤ P₀ ∧
        (∀ z ∈ ball 0 (P₀+5), ‖complexFrame T z‖ ≤ η) ∧
        ENNReal.ofReal |(physicalBlockMatrix T m (δ*a)).det| *(2*volume W) ≤ budget ∧
        ∀ u ∈ E, ∃ (G : Form ((3+h)+1) (2*d)) (P' : StoppingInput (3+h)) (b : ℝ) (hb : 0 < b),
          slopeNonlinearBlocks hd p U G = (u,y) ∧ a ≤ 2*b ∧ b ≤ 2*a ∧ P'.r/b ≤ η ∧
          ∃ S' : SampledPlanarResidual G p U P' b δ hb hδ c B R t H J M Q V,
            (fun i ↦ (binaryComplexRow i (S'.targetSection a T m) (realSlice x)).re) ∈ W

theorem projected_jet_window_volume (h d : ℕ) (hd : 4 ≤ 2*d) {c δ R t J M L P₀ : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (ht : 0 < t) (hJ : 0 ≤ J) (hM : 0 ≤ M) (hP : 0 ≤ P₀) :
    ∃ η : ℝ, 0 < η ∧ ∀ {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)}, ‖frameParameters p U‖ ≤ L →
      ∀ {B H Q V : ℝ} (Y : Set (slopeComplement (by omega : 1 ≤ 2*d) (softFlagEmbedding h) → ℝ)),
        MeasurableSet Y → ∀ A : (slopeJetRemainder hd (softFlagEmbedding h) → ℝ) → ℝ≥0∞,
        (∀ y, HasProjectedJetWindow hd p U y hδ c B R t H J M Q V P₀ η
          ((fun u ↦ (splitAfterSlopes hd (softFlagEmbedding h)).symm (u,y)) ⁻¹' Y) (A y)) →
          volume Y ≤ ∫⁻ y, A y := by
  obtain ⟨η,hη,H⟩ := projected_raw_jet_volume (c := c) (L := L) h d hd hδ hR ht hJ hM hP
  refine ⟨η,hη,?_⟩
  intro p U hp B H₀ Q V Y hY A hwin
  let e := splitAfterSlopes hd (softFlagEmbedding h)
  let Y' := e.symm ⁻¹' Y
  have he : volume Y' = volume Y :=
    (splitAfterSlopes_preserving hd (softFlagEmbedding h)).symm.measure_preimage hY.nullMeasurableSet
  rw [←he]
  change (volume.prod volume) Y' ≤ _
  rw [Measure.prod_apply_symm (e.symm.measurable hY)]
  apply lintegral_mono
  intro y
  let s := (fun u : Fin 12 → ℝ ↦ e.symm (u,y)) ⁻¹' Y
  change volume s ≤ A y
  by_cases hs : s.Nonempty
  · obtain ⟨F,P,a,ha,hy,ha₁,hσ,⟨S⟩,T,m,x,W,hm,hx,hT,hcost,hbox⟩ := hwin y hs
    apply (H hp ha ha₁ S hσ T hm hT x hx s W ?_).trans hcost
    simpa only [hy] using hbox
  · rw [Set.not_nonempty_iff_eq_empty.mp hs,measure_empty]
    exact bot_le

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
