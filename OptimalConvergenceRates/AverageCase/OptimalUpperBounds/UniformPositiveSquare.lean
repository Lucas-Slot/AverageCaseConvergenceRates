import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ChartDerivativeBounds
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PositiveUnit

/-! The positive-value branch on a common radius for every bounded normalized chart. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem uniform_positive_square {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {M ε : ℝ}
    (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1/2 ∧ ∀ f : E → ℂ, AnalyticOnNhd ℂ f (ball 0 1) →
      (∀ z ∈ ball 0 1, ‖f z‖ ≤ M) → ε ≤ (f 0).re →
      ∃ g : E → ℂ, AnalyticOnNhd ℂ g (ball 0 R) ∧ ∀ z ∈ ball 0 R,
        (g z)^2 = f z ∧ ‖g z‖^2 ≤ M ∧ ((f z).im = 0 → (g z).im = 0) := by
  let R := min (1/2:ℝ) (ε/(8*(M+1)))
  have hR : 0 < R := by dsimp [R]; positivity
  have hR' : R ≤ 1/2 := min_le_left ..
  have hRM := (le_div_iff₀ (by positivity : 0 < 8*(M+1))).mp (min_le_right .. : R ≤ ε/(8*(M+1)))
  refine ⟨R,hR,hR',?_⟩
  intro f hf hb hv
  have hi {z : E} (hz : z ∈ ball 0 R) : z ∈ ball 0 1 := ball_subset_ball (by linarith) hz
  have hpos (z : E) (hz : z ∈ ball 0 R) : 0 < (f z).re := by
    have H := chart_variation (by norm_num : (0:ℝ) < 1/2) hf hb (x := 0)
      (by norm_num [mem_ball_zero_iff]) (y := z) (ball_subset_ball (by linarith) hz)
    rw [sub_zero] at H
    have hh := (abs_le.mp ((abs_re_le_norm _).trans H)).1
    rw [sub_re] at hh
    nlinarith [mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hz).le hM]
  obtain ⟨g,hg,he,hn,hr⟩ := analytic_sqrt_unit (fun z hz ↦ hf z (hi hz)) hpos
  exact ⟨g,hg,fun z hz ↦ ⟨he z hz,(hn z hz).le.trans (hb z (hi hz)),hr z hz⟩⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
