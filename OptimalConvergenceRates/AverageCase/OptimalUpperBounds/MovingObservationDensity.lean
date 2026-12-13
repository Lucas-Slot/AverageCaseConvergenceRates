import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ObservedSelectedHeightMean

/-! # Integrating fixed-frame observation bounds over a sampled flag

The observation law retains the sampled flag as a coordinate of the output, so a
height window may depend on its projective denominator and on its center. -/

noncomputable section

open Set Metric MeasureTheory Filter
open scoped ENNReal
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem moving_observation_density {Ω Θ Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    [MeasurableSpace Y] (μ : Measure Ω) [SFinite μ] (ν : Measure Θ) [SFinite ν]
    (σ : Measure Y) [SFinite σ] {K : Set Θ} (hK : MeasurableSet K)
    {E : Set (Ω × Θ)} (hE : MeasurableSet E) (hEK : ∀ z ∈ E, z.2 ∈ K)
    (obs : Ω × Θ → Y) (ho : Measurable obs) {J : ℝ≥0∞} (hJ : J ≠ ⊤)
    (hfixed : ∀ θ ∈ K, ∀ w : Y → ℝ≥0∞, Measurable w →
      (∫⁻ F in (fun F ↦ (F, θ)) ⁻¹' E, w (obs (F, θ)) ∂μ) ≤ J * ∫⁻ v, w v ∂σ)
    (w : Θ × Y → ℝ≥0∞) (hw : Measurable w) :
    (∫⁻ z in E, w (z.2, obs z) ∂μ.prod ν) ≤ J * ∫⁻ v, w v ∂(ν.restrict K).prod σ := by
  let f := E.indicator (fun z : Ω × Θ ↦ w (z.2, obs z))
  have hf : Measurable f := (hw.comp (measurable_snd.prodMk ho)).indicator hE
  have H (θ : Θ) : (∫⁻ F, f (F, θ) ∂μ) ≤
      K.indicator (fun θ ↦ J * ∫⁻ v, w (θ, v) ∂σ) θ := by
    by_cases ht : θ ∈ K
    · rw [indicator_of_mem ht]
      have he (F : Ω) : f (F, θ) = ((fun F ↦ (F, θ)) ⁻¹' E).indicator
          (fun F ↦ w (θ, obs (F, θ))) F := by
        by_cases h : (F, θ) ∈ E <;> simp [f, h]
      simp only [he, lintegral_indicator (hE.preimage measurable_prodMk_right)]
      exact hfixed θ ht _ (hw.comp measurable_prodMk_left)
    · have he (F : Ω) : f (F, θ) = 0 := indicator_of_notMem (fun hz ↦ ht (hEK (F, θ) hz)) _
      simp only [he, lintegral_zero, zero_le]
  rw [← lintegral_indicator hE, lintegral_prod_symm _ hf.aemeasurable]
  apply (lintegral_mono H).trans_eq
  rw [lintegral_indicator hK, lintegral_const_mul' _ _ hJ, ← lintegral_prod _ hw.aemeasurable]

/-- Divide a jointly measured height by the volume swept out by each form's moving flag. -/
theorem swept_height_mean {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    (μ : Measure Ω) [SFinite μ] (ν : Measure Θ) [SFinite ν] (b : Ω → ℝ≥0∞)
    (g : Ω × Θ → ℝ≥0∞) (hg : Measurable g) {v K : ℝ≥0∞} (hv : v ≠ 0) (hv' : v ≠ ⊤)
    (hs : ∀ F, b F ≠ 0 → ∃ A : Set Θ, MeasurableSet A ∧ v ≤ ν A ∧ ∀ θ ∈ A, b F ≤ g (F, θ))
    (hcost : (∫⁻ z, g z ∂μ.prod ν) ≤ v * K) :
    ∃ B : Ω → ℝ≥0∞, Measurable B ∧ (∀ F, b F ≤ B F) ∧ (∫⁻ F, B F ∂μ) ≤ K := by
  let B (F : Ω) := v⁻¹ * ∫⁻ θ, g (F, θ) ∂ν
  have hm : Measurable B := hg.lintegral_prod_right'.const_mul _
  refine ⟨B, hm, ?_, ?_⟩
  · intro F
    by_cases h : b F = 0
    · rw [h]; exact bot_le
    obtain ⟨A, hA, ha, hh⟩ := hs F h
    have H : b F * v ≤ ∫⁻ θ, g (F, θ) ∂ν := calc
      b F * v ≤ b F * ν A := mul_le_mul_of_nonneg_left ha bot_le
      _ = ∫⁻ _ in A, b F ∂ν := (setLIntegral_const A (b F)).symm
      _ ≤ ∫⁻ θ in A, g (F, θ) ∂ν := lintegral_mono_ae ((ae_restrict_mem hA).mono hh)
      _ ≤ _ := setLIntegral_le_lintegral _ _
    calc b F = v⁻¹ * (b F * v) := by rw [mul_left_comm, ENNReal.inv_mul_cancel hv hv', mul_one]
         _ ≤ _ := mul_le_mul_of_nonneg_left H bot_le
  · dsimp only [B]
    rw [lintegral_const_mul _ hg.lintegral_prod_right', ← lintegral_prod _ hg.aemeasurable]
    apply (mul_le_mul_of_nonneg_left hcost (bot_le : 0 ≤ v⁻¹)).trans_eq
    rw [← mul_assoc, ENNReal.inv_mul_cancel hv hv', one_mul]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
