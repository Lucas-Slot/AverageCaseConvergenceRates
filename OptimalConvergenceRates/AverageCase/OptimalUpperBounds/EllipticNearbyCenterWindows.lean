import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticNearbyCenterGrowth

/-! Continuity transports the strict radial windows from a true center.
The two cubic trace coordinates retain their linear dependence on mesh size. -/

noncomputable section

open Set Metric Filter
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private theorem unchanged_width (D w₄ w₃ w₂ a δ : ℝ) (i : Fin 12) (h₇ : i ≠ 7) (h₈ : i ≠ 8) :
    ellipticNonlinearWidths D w₄ w₃ δ w₂ a i = ellipticNonlinearWidths D w₄ w₃ 0 w₂ a i := by
  fin_cases i <;> simp [ellipticNonlinearWidths] at *

theorem elliptic_nearby_radial_window {D K w₄ w₃ w₂ a : ℝ} (frame : EllipticCubicFrame D)
    {w raw : (Fin 2 → ℝ) → Fin 12 → ℝ} {x : Fin 2 → ℝ}
    (hK : 0 ≤ K) (hw : ContinuousAt w x) (hball : ‖w x‖ < D)
    (he : ∀ᶠ z in 𝓝 x, frame.chart (w z) = raw z)
    (htrace : ∀ᶠ z in 𝓝 x, |w z 7| ≤ K*‖z-x‖ ∧ |w z 8| ≤ K*‖z-x‖)
    (hstrict : ∀ i : Fin 12, i ≠ 7 → i ≠ 8 → |w x i| < ellipticNonlinearWidths D w₄ w₃ 0 w₂ a i) :
    ∃ ε > 0, ∀ Δ : ℝ, 0 < Δ → Δ ≤ ε → ∀ z : Fin 2 → ℝ, ‖x-z‖ ≤ Δ →
      raw z ∈ ellipticRadialWindow frame w₄ w₃ (K*Δ) w₂ a := by
  let W := ellipticNonlinearWidths D w₄ w₃ 0 w₂ a
  have H (i : Fin 12) : ∀ᶠ z in 𝓝 x, i ≠ 7 → i ≠ 8 → |w z i| < W i := by
    by_cases h₇ : i=7
    · exact .of_forall fun _ h _ ↦ (h h₇).elim
    by_cases h₈ : i=8
    · exact .of_forall fun _ _ h ↦ (h h₈).elim
    have hc : ContinuousAt (fun z ↦ |w z i|) x := ((continuous_apply i).continuousAt.comp hw).abs
    exact (hc.eventually_lt_const (hstrict i h₇ h₈)).mono fun _ hz _ _ ↦ hz
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp
    ((hw.norm.eventually_lt_const hball).and (he.and (htrace.and (eventually_all.mpr H))))
  refine ⟨δ/2,half_pos hδ,?_⟩
  intro Δ _ hΔ z hx
  have hz : dist z x < δ := by rw [dist_comm,dist_eq_norm]; linarith only [hx,hΔ,hδ]
  obtain ⟨hb,he,htr,hw'⟩ := hd hz
  have hk : K*‖z-x‖ ≤ K*Δ := mul_le_mul_of_nonneg_left (by rwa [norm_sub_rev]) hK
  have hwidth (i : Fin 12) :
      |w z i| ≤ ellipticNonlinearWidths D w₄ w₃ (K*Δ) w₂ a i := by
    by_cases h₇ : i=7
    · subst i
      simpa [ellipticNonlinearWidths] using htr.1.trans hk
    by_cases h₈ : i=8
    · subst i
      simpa [ellipticNonlinearWidths] using htr.2.trans hk
    rw [unchanged_width D w₄ w₃ w₂ a (K*Δ) i h₇ h₈]
    exact (hw' i h₇ h₈).le
  exact ⟨w z,⟨mem_closedBall_zero_iff.mpr hb.le,⟨fun i ↦ (abs_le.mp (hwidth i)).1,
    fun i ↦ (abs_le.mp (hwidth i)).2⟩⟩,he⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
