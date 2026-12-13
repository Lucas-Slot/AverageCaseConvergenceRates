import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RawStoppedJetVolume

/-! Gaussian integration of fixed-center boxes of true stopped Taylor rows.
The center, frame, scale and output widths can depend on all frozen
coordinates. The twelve moving Gaussian coordinates are integrated first. -/

noncomputable section
open Set Metric Complex Matrix MeasureTheory
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def HasStoppedJetWindow {h d : ℕ} (hd : 4 ≤ 2*d) (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h))
    (y : binaryComplement hd (softFlagEmbedding h) → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (c B R t H J M Q V P₀ η : ℝ) (E : Set (Fin 12 → ℝ)) (budget : ℝ≥0∞) : Prop :=
  E.Nonempty →
    let form (v : Fin 12 → ℝ) := binaryFiberForm hd p U v y
    ∃ (q : Fin 12 → ℝ) (P : StoppingInput (3+h)) (a : ℝ) (ha : 0 < a),
      a ≤ 1 ∧ P.r/a ≤ η ∧ Nonempty (SampledPlanarResidual (form q) p U P a δ ha hδ c B R t H J M Q V) ∧
      ∃ (T : ChartFrame 2) (m : ℝ) (x : Fin 2 → ℝ) (W : Set (Fin 12 → ℝ)), m ≠ 0 ∧ ‖x‖ ≤ P₀ ∧
        (∀ z ∈ ball 0 (P₀+5), ‖complexFrame T z‖ ≤ η) ∧ ENNReal.ofReal |(physicalBlockMatrix T m (δ*a)).det| * (2*volume W) ≤ budget ∧
        ∀ u ∈ E, ∃ (P' : StoppingInput (3+h)) (b : ℝ) (hb : 0 < b), a ≤ 2*b ∧ b ≤ 2*a ∧ P'.r/b ≤ η ∧
          ∃ S' : SampledPlanarResidual (form u) p U P' b δ hb hδ c B R t H J M Q V,
            (fun i ↦ (binaryComplexRow i (S'.targetSection a T m) (realSlice x)).re) ∈ W

theorem physical_jet_probability (h d : ℕ) (hd : 4 ≤ 2*d) {c δ R t J M L P₀ : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (ht : 0 < t) (hJ : 0 ≤ J) (hM : 0 ≤ M) (hP : 0 ≤ P₀) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)}, ‖frameParameters p U‖ ≤ L →
      ∀ {B H Q V : ℝ} (E : Set ((Fin 12 → ℝ) × (binaryComplement hd (softFlagEmbedding h) → ℝ))),
        MeasurableSet E → ∀ A : (binaryComplement hd (softFlagEmbedding h) → ℝ) → ℝ≥0∞,
        (∀ y, HasStoppedJetWindow hd p U y hδ c B R t H J M Q V P₀ η ((fun u ↦ (u,y)) ⁻¹' E) (A y)) →
          law ((3+h)+1) (2*d) (binaryFiberJet hd p U ⁻¹' E) ≤ ENNReal.ofReal C*∫⁻ y, A y := by
  obtain ⟨η,hη,H⟩ := raw_stopped_jet_volume (c := c) (L := L) h d hd hδ hR ht hJ hM hP
  obtain ⟨C,hC,Hdensity⟩ := uniform_projectiveTaylorBlock_volume (n := 3+h) (d := d) (le_rfl : 2*d ≤ 2*d) L
  refine ⟨η,C,hη,hC,?_⟩
  intro p U hp B H₀ Q V E hE A hwin
  let e := splitBinaryJet hd (softFlagEmbedding h)
  have he : binaryFiberJet hd p U = e ∘ projectiveTaylorBlock le_rfl p U :=
    funext fun F ↦ congrArg e (fullTaylorCoordinates_apply p U F)
  rw [he,Set.preimage_comp]
  apply (Hdensity p U hp _ (e.measurable hE)).trans
  rw [(splitBinaryJet_preserving hd (softFlagEmbedding h)).measure_preimage hE.nullMeasurableSet]
  apply mul_le_mul_of_nonneg_left _ (bot_le : 0 ≤ ENNReal.ofReal C)
  change (volume.prod volume) E ≤ _
  rw [Measure.prod_apply_symm hE]
  apply lintegral_mono
  intro y
  let s := (fun u : Fin 12 → ℝ ↦ (u,y)) ⁻¹' E
  by_cases hs : s.Nonempty
  · obtain ⟨q,P,a,ha,ha₁,hσ,⟨S⟩,T,m,x,W,hm,hx,hT,hcost,hbox⟩ := hwin y hs
    exact (H hp y q ha ha₁ S hσ T hm hT x hx s W hbox).trans hcost
  · change volume s ≤ _
    rw [Set.not_nonempty_iff_eq_empty.mp hs,measure_empty]
    exact bot_le

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
