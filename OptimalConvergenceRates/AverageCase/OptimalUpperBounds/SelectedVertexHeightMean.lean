import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SelectedDiskEnvelope

/-! A selected center may have a sample-dependent neighborhood. The two
center equations compensate the area of its shrinking disk. Fatou's lemma
gives a measurable majorant for the height without requiring measurability
of a chosen center or of the optimal certificate. -/

noncomputable section

open Set Metric MeasureTheory Filter
open scoped ENNReal
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem selected_vertex_height_mean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    (h : Ω → ℝ≥0∞) (G : ℕ → Ω × (Fin 2 → ℝ) → ℝ≥0∞) (hG : ∀ n, Measurable (G n))
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (B : ℝ≥0∞)
    (hvertex : ∀ ω, h ω ≠ 0 → ∀ᶠ n in atTop, ∃ d : Fin 2 → ℝ, ∀ x ∈ closedBall d (ε n), h ω ≤ G n (ω,x))
    (hbudget : ∀ n, (∫⁻ z, G n z ∂μ.prod volume) ≤ ENNReal.ofReal ((2*ε n)^2)*B) :
    ∃ H : Ω → ℝ≥0∞, Measurable H ∧ (∀ ω, h ω ≤ H ω) ∧ (∫⁻ ω, H ω ∂μ) ≤ B := by
  obtain ⟨hm, hpoint, hmean⟩ := selected_vertex_envelope μ G hG ε hε B hbudget
  refine ⟨_, hm, ?_, hmean⟩
  intro ω
  by_cases hz : h ω = 0
  · rw [hz]; exact bot_le
  · exact hpoint ω _ (hvertex ω hz)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
