import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PositiveTaylorTest

/-! Quadratic accuracy of the linear Taylor polynomial on a complex ball. -/

noncomputable section
open Set Metric Complex Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem chart_linear_error {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : E → F} {R : NNReal} (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (closedBall 0 R))
    {M : ℝ} (hb : ∀ z ∈ closedBall 0 R, ‖f z‖ ≤ M) (v : E) (hv : ‖v‖ ≤ (R:ℝ)/2) :
    ‖f v-(f 0+(fderiv ℂ f 0) v)‖ ≤ (2*M/(R:ℝ)^2)*‖v‖^2 := by
  obtain ⟨p,hp⟩ := hf 0 (mem_closedBall_self R.coe_nonneg)
  have H := directional_taylor_control hp hR (fun z hz ↦ (hf z hz).differentiableAt.differentiableWithinAt) hb v
  have hR' : 0 < (R:ℝ) := hR
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb 0 (mem_closedBall_self R.coe_nonneg))
  have he := geometric_taylor_remainder (H.2 (by linarith)) hM (by positivity)
    ((div_le_iff₀ hR').mpr (by linarith)) H.1 2
  have h₀ : p 0 (fun _ ↦ v)=f 0 := by simpa using hp.coeff_zero (fun _ ↦ v)
  have h₁ : p 1 (fun _ ↦ v)=(fderiv ℂ f 0) v := by rw [hp.fderiv_eq]; rfl
  simp only [sum_range_succ,sum_range_zero,zero_add,h₀,h₁] at he
  exact he.trans_eq (by rw [div_pow]; ring)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
