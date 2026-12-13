import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SelectedVertexProbability

/-! Explicit, jointly measurable envelopes for moving-center disk observations. -/

noncomputable section

open Set Metric MeasureTheory Filter
open scoped ENNReal
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- The area-normalized Fatou majorant of a sequence of observations in a plane. -/
def selectedVertexEnvelope {Ω : Type*} (G : ℕ → Ω × (Fin 2 → ℝ) → ℝ≥0∞)
    (ε : ℕ → ℝ) (ω : Ω) : ℝ≥0∞ :=
  liminf (fun n ↦ (ENNReal.ofReal ((2 * ε n) ^ 2))⁻¹ * (∫⁻ y, G n (ω, y))) atTop

theorem selected_vertex_envelope {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    (G : ℕ → Ω × (Fin 2 → ℝ) → ℝ≥0∞) (hG : ∀ n, Measurable (G n))
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (B : ℝ≥0∞)
    (hbudget : ∀ n, (∫⁻ z, G n z ∂μ.prod volume) ≤ ENNReal.ofReal ((2*ε n)^2)*B) :
    Measurable (selectedVertexEnvelope G ε) ∧
      (∀ ω (z : ℝ≥0∞), (∀ᶠ n in atTop, ∃ d : Fin 2 → ℝ,
        ∀ x ∈ closedBall d (ε n), z ≤ G n (ω, x)) → z ≤ selectedVertexEnvelope G ε ω) ∧
      (∫⁻ ω, selectedVertexEnvelope G ε ω ∂μ) ≤ B := by
  let w (n : ℕ) := ENNReal.ofReal ((2*ε n)^2)
  have hw (n) : w n ≠ 0 := (ENNReal.ofReal_pos.mpr (by have := hε n; positivity)).ne'
  have htop (n) : w n ≠ ⊤ := ENNReal.ofReal_ne_top
  let g (n : ℕ) (ω : Ω) := (w n)⁻¹*(∫⁻ x, G n (ω,x))
  have hg (n : ℕ) : Measurable (g n) := (hG n).lintegral_prod_right'.const_mul _
  refine ⟨Measurable.liminf hg, ?_, ?_⟩
  · intro ω z hvertex
    apply le_liminf_of_le (by isBoundedDefault)
    filter_upwards [hvertex] with n hn
    obtain ⟨d,hd⟩ := hn
    have H : z*w n ≤ ∫⁻ x, G n (ω,x) := by
      calc _ = ∫⁻ _x in closedBall d (ε n), z := by
               rw [setLIntegral_const,Real.volume_pi_closedBall _ (hε n).le,Fintype.card_fin]
           _ ≤ ∫⁻ x in closedBall d (ε n), G n (ω,x) :=
               lintegral_mono_ae ((ae_restrict_mem (μ := volume) measurableSet_closedBall).mono hd)
           _ ≤ _ := setLIntegral_le_lintegral _ _
    calc z = (w n)⁻¹*(z*w n) := by rw [mul_left_comm,ENNReal.inv_mul_cancel (hw n) (htop n),mul_one]
         _ ≤ _ := mul_le_mul_of_nonneg_left H bot_le
  · apply (lintegral_liminf_le hg).trans
    apply liminf_le_of_frequently_le'
    apply Eventually.frequently
    filter_upwards with n
    change (∫⁻ ω, (w n)⁻¹*(∫⁻ x, G n (ω,x)) ∂μ) ≤ B
    rw [lintegral_const_mul _ (hG n).lintegral_prod_right',←lintegral_prod _ (hG n).aemeasurable]
    apply (mul_le_mul_of_nonneg_left (hbudget n) (bot_le : 0 ≤ (w n)⁻¹)).trans_eq
    change (w n)⁻¹*(w n*B)=B
    rw [←mul_assoc,ENNReal.inv_mul_cancel (hw n) (htop n),one_mul]

/-- The selected height as an explicit function of the observations and their source domain. -/
def observedSelectedEnvelope {Ω Y : Type*} (E : Set Ω) (s : Set (Fin 2 → ℝ))
    (obs : Ω × (Fin 2 → ℝ) → Y) (w : ℕ → (Fin 2 → ℝ) × Y → ℝ≥0∞) (ε : ℕ → ℝ) :
    Ω → ℝ≥0∞ :=
  selectedVertexEnvelope (fun n ↦ (E ×ˢ s).indicator
    (fun z : Ω × (Fin 2 → ℝ) ↦ w n (z.2, obs z))) ε

theorem observed_selected_envelope {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (μ : Measure Ω) [SFinite μ] (ν : Measure Y) [SFinite ν]
    {E : Set Ω} (hE : MeasurableSet E) {s : Set (Fin 2 → ℝ)} (hs : MeasurableSet s)
    (obs : Ω × (Fin 2 → ℝ) → Y) (ho : Measurable obs) {J : ℝ≥0∞} (hJ : J ≠ ⊤)
    (hdensity : ∀ y ∈ s, ∀ w : Y → ℝ≥0∞, Measurable w →
      (∫⁻ F in E, w (obs (F, y)) ∂μ) ≤ J * ∫⁻ v, w v ∂ν)
    (w : ℕ → (Fin 2 → ℝ) × Y → ℝ≥0∞) (hw : ∀ n, Measurable (w n))
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (K : ℝ≥0∞)
    (hbudget : ∀ n, J * (∫⁻ z, w n z ∂volume.prod ν) ≤ ENNReal.ofReal ((2 * ε n) ^ 2) * K) :
    let B := observedSelectedEnvelope E s obs w ε
    Measurable B ∧ (∀ F ∈ E, ∀ b : ℝ≥0∞, (∀ᶠ n in atTop, ∃ d : Fin 2 → ℝ,
      ∀ y ∈ closedBall d (ε n), y ∈ s ∧ b ≤ w n (y, obs (F, y))) → b ≤ B F) ∧
      (∫⁻ F, B F ∂μ) ≤ K := by
  intro B
  let G (n : ℕ) := (E ×ˢ s).indicator (fun z : Ω × (Fin 2 → ℝ) ↦ w n (z.2, obs z))
  have hm (n) : Measurable (G n) := ((hw n).comp (measurable_snd.prodMk ho)).indicator (hE.prod hs)
  have hb (n : ℕ) : (∫⁻ z, G n z ∂μ.prod volume) ≤ ENNReal.ofReal ((2 * ε n) ^ 2) * K := by
    have H (y : Fin 2 → ℝ) : (∫⁻ F, G n (F, y) ∂μ) ≤ J * (∫⁻ v, w n (y, v) ∂ν) := by
      by_cases hy : y ∈ s
      · have he (F : Ω) : G n (F, y) = E.indicator (fun F ↦ w n (y, obs (F, y))) F := by
          by_cases h : F ∈ E <;> simp [G, h, hy]
        simp only [he, lintegral_indicator hE]
        exact hdensity y hy _ ((hw n).comp measurable_prodMk_left)
      · have he (F : Ω) : G n (F, y) = 0 := by simp [G, hy]
        simp only [he, lintegral_zero, zero_le]
    rw [lintegral_prod_symm _ (hm n).aemeasurable]
    apply (lintegral_mono H).trans
    rw [lintegral_const_mul' _ _ hJ, ← lintegral_prod _ (hw n).aemeasurable]
    exact hbudget n
  obtain ⟨hmB, hB, hmean⟩ := selected_vertex_envelope μ G hm ε hε K hb
  refine ⟨hmB, ?_, hmean⟩
  intro F hF b hvertex
  apply hB F b
  filter_upwards [hvertex] with n hn
  obtain ⟨d, hd⟩ := hn
  refine ⟨d, fun y hy ↦ ?_⟩
  obtain ⟨hys, hby⟩ := hd y hy
  simpa only [G, indicator_of_mem (show (F, y) ∈ E ×ˢ s from ⟨hF, hys⟩)] using hby


end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
