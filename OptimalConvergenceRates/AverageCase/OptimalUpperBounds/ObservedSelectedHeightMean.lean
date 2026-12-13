import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SelectedVertexHeightMean

/-! # Integrating an observed height around a sample-dependent center -/

noncomputable section

open Set Metric MeasureTheory Filter
open scoped ENNReal
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem observed_selected_height_mean {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (μ : Measure Ω) [SFinite μ] (ν : Measure Y) [SFinite ν]
    {E : Set Ω} (hE : MeasurableSet E) {s : Set (Fin 2 → ℝ)} (hs : MeasurableSet s)
    (obs : Ω × (Fin 2 → ℝ) → Y) (ho : Measurable obs) {J : ℝ≥0∞} (hJ : J ≠ ⊤)
    (hdensity : ∀ y ∈ s, ∀ w : Y → ℝ≥0∞, Measurable w →
      (∫⁻ F in E, w (obs (F, y)) ∂μ) ≤ J * ∫⁻ v, w v ∂ν)
    (b : Ω → ℝ≥0∞) (w : ℕ → (Fin 2 → ℝ) × Y → ℝ≥0∞) (hw : ∀ n, Measurable (w n))
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (K : ℝ≥0∞)
    (hvertex : ∀ F, b F ≠ 0 → F ∈ E ∧ ∀ᶠ n in atTop, ∃ d : Fin 2 → ℝ,
      ∀ y ∈ closedBall d (ε n), y ∈ s ∧ b F ≤ w n (y, obs (F, y)))
    (hbudget : ∀ n, J * (∫⁻ z, w n z ∂volume.prod ν) ≤ ENNReal.ofReal ((2 * ε n) ^ 2) * K) :
    ∃ B : Ω → ℝ≥0∞, Measurable B ∧ (∀ F, b F ≤ B F) ∧ (∫⁻ F, B F ∂μ) ≤ K := by
  obtain ⟨hm, hall, hmean⟩ := observed_selected_envelope μ ν hE hs obs ho hJ hdensity w hw
    ε hε K hbudget
  refine ⟨_, hm, ?_, hmean⟩
  intro F
  by_cases hz : b F = 0
  · rw [hz]; exact bot_le
  · obtain ⟨hF, hx⟩ := hvertex F hz
    exact hall F hF _ hx

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
