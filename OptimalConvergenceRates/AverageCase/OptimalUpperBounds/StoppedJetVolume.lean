import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TargetHardBounds

/-! Uniform fixed-center Taylor volume for a fiber of actual stopped
forms at comparable parent scales. Each endpoint supplies its own
stopping witness. Their hard derivative windows follow from the stops. -/

noncomputable section
open Set Metric Complex Filter Finset MeasureTheory
open scoped Topology ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem stopped_jet_target_volume (h d : ℕ) (hd : 4 ≤ 2*d) {c δ R t M L P₀ : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (ht : 0 < t) (hM : 0 ≤ M) (hP : 0 ≤ P₀) :
    ∃ b τ : ℝ, 0 < b ∧ 0 < τ ∧ ∀ {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)}, ‖frameParameters p U‖ ≤ L →
      ∀ {a : ℝ} (ha : 0 < a), a ≤ 1 → ∀ {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
        {B H J Q V : ℝ} (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V), P.r/a ≤ τ →
        ∀ (T : ChartFrame 2) {m : ℝ}, m ≠ 0 → (∀ z ∈ ball 0 (P₀+5), ‖complexFrame T z‖ ≤ τ) →
        ∀ (G : Form ((3+h)+1) (2*d)), G-F ∈ hardPlaneKernel p U → ∀ E : Set (Fin 12 → ℝ),
        let forms := physicalCoefficientForm hd p U T m (δ*a) G
        (∀ u ∈ E, ∃ (P' : StoppingInput (3+h)) (a' : ℝ) (ha' : 0 < a'),
          a ≤ 2*a' ∧ a' ≤ 2*a ∧ Nonempty (SampledPlanarResidual (forms u) p U P' a' δ ha' hδ c B R t H J M Q V)) →
        ∀ (x : Fin 2 → ℝ), ‖x‖ ≤ P₀ → ∀ K : (Fin 12 → ℝ) → (Fin 2 → ℂ) → (Fin (1+h) → ℂ),
        (∀ u ∈ E, ∀ᶠ z in 𝓝 (realSlice x), ‖K u z‖ ≤ b ∧
          fiberGradient (S.targetValue T (2/(δ^2*a^4)) (forms u)) (z,K u z) = 0) →
        let A (u : Fin 12 → ℝ) (i : Fin 12) := (binaryComplexRow i
          (fun z ↦ S.targetValue T m (forms u) (z,K u z)) (realSlice x)).re
        ∀ W : Set (Fin 12 → ℝ), MapsTo A E W → volume E ≤ 2*volume W := by
  obtain ⟨bMax,hbMax,hhard⟩ := target_hard_bounds (c := c) (L := L) h d (by omega) hδ hR ht hM
  obtain ⟨b,hb',hb,hbb,hh',hvol⟩ := physical_jet_target_volume (c := c) (L := L) h d hd hδ hR hP hbMax
  obtain ⟨τ,hτ,hτ',H⟩ := hhard hh'
  refine ⟨b,τ,hb,hτ,?_⟩
  intro p U hp a ha ha₁ F P B H₀ J Q V S hσ T m hm hT G hGF E forms hE x hx K hK A W hbox
  have hμ : 0 < 2/(δ^2*a^4) := by positivity
  apply hvol hp ha ha₁ S T hm hμ.ne' (fun z hz ↦ (hT z hz).trans hτ') G E _ x hx K hK W hbox
  intro u hu z hz
  obtain ⟨P',a',ha',hab,hba,⟨S'⟩⟩ := hE u hu
  have hslot := physicalCoefficientForm_mem_fiber hd p U T m (δ*a) G u
  have hsub : forms u-F ∈ hardPlaneKernel p U := sub_add_sub_cancel (forms u) G F ▸
    (hardPlaneKernel p U).add_mem hslot hGF
  obtain ⟨hg,hh⟩ := H hp ha ha' ha₁ S S' hab hba hsub hσ T z (hT z hz)
  exact ⟨hg,fun w hw ↦ hh w (closedBall_subset_closedBall hbb hw)⟩

theorem stopped_jet_box_volume (h d : ℕ) (hd : 4 ≤ 2*d) {c δ R t M L P₀ : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (ht : 0 < t) (hM : 0 ≤ M) (hP : 0 ≤ P₀) :
    ∃ b τ : ℝ, 0 < b ∧ 0 < τ ∧ ∀ {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)}, ‖frameParameters p U‖ ≤ L →
      ∀ {a : ℝ} (ha : 0 < a), a ≤ 1 → ∀ {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
        {B H J Q V : ℝ} (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V), P.r/a ≤ τ →
        ∀ (T : ChartFrame 2) {m : ℝ}, m ≠ 0 → (∀ z ∈ ball 0 (P₀+5), ‖complexFrame T z‖ ≤ τ) →
        ∀ (G : Form ((3+h)+1) (2*d)), G-F ∈ hardPlaneKernel p U → ∀ E : Set (Fin 12 → ℝ),
        let forms := physicalCoefficientForm hd p U T m (δ*a) G
        (∀ u ∈ E, ∃ (P' : StoppingInput (3+h)) (a' : ℝ) (ha' : 0 < a'),
          a ≤ 2*a' ∧ a' ≤ 2*a ∧ Nonempty (SampledPlanarResidual (forms u) p U P' a' δ ha' hδ c B R t H J M Q V)) →
        ∀ (x : Fin 2 → ℝ), ‖x‖ ≤ P₀ → ∀ K : (Fin 12 → ℝ) → (Fin 2 → ℂ) → (Fin (1+h) → ℂ),
        (∀ u ∈ E, ∀ᶠ z in 𝓝 (realSlice x), ‖K u z‖ ≤ b ∧
          fiberGradient (S.targetValue T (2/(δ^2*a^4)) (forms u)) (z,K u z) = 0) →
        let A (u : Fin 12 → ℝ) (i : Fin 12) := (binaryComplexRow i
          (fun z ↦ S.targetValue T m (forms u) (z,K u z)) (realSlice x)).re
        ∀ w : Fin 12 → ℝ, (∀ i, 0 ≤ w i) → MapsTo A E (rectangularBox w) →
          volume E ≤ ENNReal.ofReal (2*∏ i, 2*w i) := by
  obtain ⟨b,τ,hb,hτ,H⟩ := stopped_jet_target_volume (c := c) (L := L) h d hd hδ hR ht hM hP
  refine ⟨b,τ,hb,hτ,?_⟩
  intro p U hp a ha ha₁ F P B H₀ J Q V S hσ T m hm hT G hGF E forms hE x hx K hK A w hw hbox
  exact (H hp ha ha₁ S hσ T hm hT G hGF E hE x hx K hK _ hbox).trans_eq (twice_rectangularBox_volume w hw)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
