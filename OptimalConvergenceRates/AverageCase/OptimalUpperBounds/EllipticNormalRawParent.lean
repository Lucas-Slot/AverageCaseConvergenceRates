import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticNormalRawDirections

/-! A Taylor parent in the original axes at the measured normal center, with
scale bounds inherited from the true sampled parent. -/

noncomputable section

open Set Metric Complex Matrix
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem EllipticAngularParent.raw_parent {f x w D τ A} (J : EllipticAngularParent f x w D τ A)
    (hD : 1 ≤ D) (hτ : 0 < τ) (hs : |w 1| ≤ 1) (hd : |w 2| ≤ 2) (hd₀ : w 2 ≠ 0) :
    let E := 2*8^6*D
    let p := vertexFrameSeries J.series ![1,0] ![w 1,w 2]
    ∃ V : TaylorParent 2, V.f=(fun z ↦ f (realSlice x+z)) ∧ HasFPowerSeriesAt V.f p 0 ∧
      1/(V.L:ℝ)^2 ≤ E*τ^2 ∧ V.K/(V.L:ℝ)^2 ≤ E*τ^2 ∧ (V.f 0).re ≤ D ∧
      ∀ y : Fin 2 → ℝ, ‖y‖ ≤ 1 → |directionalCoeff p (realSlice y) 5| ≤ 32*D*τ := by
  intro E p
  have hn : ‖(![1,0] : Fin 2 → ℝ)‖ ≤ 2 := (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    (by intro i; fin_cases i <;> norm_num)
  have he : ‖(![w 1,w 2] : Fin 2 → ℝ)‖ ≤ 2 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro i; fin_cases i
    · exact hs.trans (by norm_num)
    · exact hd
  have ht : J.parent.K/(J.parent.L:ℝ)^2 ≤ D*τ^2 :=
    (div_le_div_of_nonneg_right (by linarith only [J.parent.bound_nonneg]) (sq_nonneg _)).trans J.tail
  obtain ⟨V,hV,hr,ht',_⟩ := vertex_translated_parent J.parent (x:=0) hD
    (by simp) hn he J.radius ht
  have hzero : realSlice (0 : Fin 2 → ℝ)=0 := by ext i; simp [realSlice]
  have hseries : HasFPowerSeriesAt J.parent.f J.series (realSlice 0) := hzero.symm ▸ J.expansion
  have hp : HasFPowerSeriesAt V.f p 0 := hV ▸ vertexFrameSeries_analytic hseries _ _
  have hrep : V.f=(fun z ↦ f (realSlice x+z)) := by
    rw [hV,J.represents,Function.comp_assoc,elliptic_restore_chart x _ hd₀]
    rfl
  have hval : V.f 0=J.parent.f 0 := by rw [hV]; simp [vertexFrameChart,hzero]
  have h₀ : (J.parent.f 0).re ≤ D := by
    have H := (le_abs_self _).trans (J.low 0 (by decide) 0 (by simp))
    simpa only [directionalCoeff,J.expansion.coeff_zero] using H
  refine ⟨V,hrep,hp,hr,(div_le_div_of_nonneg_right (by linarith only [V.bound_nonneg]) (sq_nonneg _)).trans ht',
    hval.symm ▸ h₀,?_⟩
  intro y hy
  rw [elliptic_frame_raw_direction]
  exact (elliptic_directional_on_double J.series 5 J.fifth _
    ((elliptic_normal_from_raw_norm hs hd y).trans (by linarith only [hy]))).trans_eq (by ring)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
