import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! Dimension-independent derivative bounds and variation on inner holomorphic charts. -/

noncomputable section

open Set Metric
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

theorem chart_fderiv_bound {f : E → F} {R δ M : ℝ} (hδ : 0 < δ)
    (hf : ∀ z ∈ ball 0 R, AnalyticAt ℂ f z)
    (hb : ∀ z ∈ ball 0 R, ‖f z‖ ≤ M) {z : E} (hz : z ∈ ball 0 (R-δ)) :
    ‖fderiv ℂ f z‖ ≤ 2*M/δ := by
  have H (y) (hy : y ∈ ball z δ) : y ∈ ball 0 R := by
    apply mem_ball_zero_iff.mpr
    have hh := norm_add_le (y-z) z
    rw [sub_add_cancel] at hh
    linarith [mem_ball_zero_iff.mp hz, mem_ball_iff_norm.mp hy]
  have hzR := H z (mem_ball_self hδ)
  apply Complex.norm_fderiv_le_div_of_mapsTo_ball
    (fun y hy ↦ (hf y (H y hy)).differentiableAt.differentiableWithinAt) _ hδ
  intro y hy
  rw [mem_closedBall,dist_eq_norm]
  linarith [norm_sub_le (f y) (f z),hb y (H y hy),hb z hzR]

/-- Every fixed-direction derivative on the inner chart obeys the same Lipschitz
estimate, in all complex parameter coordinates simultaneously. -/
theorem chart_variation {f : E → F} {R δ M : ℝ} (hδ : 0 < δ)
    (hf : ∀ z ∈ ball 0 R, AnalyticAt ℂ f z)
    (hb : ∀ z ∈ ball 0 R, ‖f z‖ ≤ M) {x y : E}
    (hx : x ∈ ball 0 (R-δ)) (hy : y ∈ ball 0 (R-δ)) :
    ‖f y-f x‖ ≤ (2*M/δ)*‖y-x‖ := by
  apply (convex_ball (0:E) (R-δ)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℂ) _ _ hx hy
  · intro z hz
    exact (hf z (ball_subset_ball (by linarith) hz)).differentiableAt
  · exact fun z hz ↦ chart_fderiv_bound hδ hf hb hz

/-- Bounded fourth-order stopping families have uniform control of the gradient
and its first two derivatives on nested balls. -/
theorem chart_derivative_variation {f : E → F} {R δ M : ℝ} (hδ : 0 < δ)
    (hf : ∀ z ∈ ball 0 R, AnalyticAt ℂ f z)
    (hb : ∀ z ∈ ball 0 R, ‖f z‖ ≤ M) {x y : E}
    (hx : x ∈ ball 0 (R-3*δ)) (hy : y ∈ ball 0 (R-3*δ)) :
    ‖fderiv ℂ f y - fderiv ℂ f x‖ ≤ (2/δ)^2*M*‖y-x‖ ∧
    ‖fderiv ℂ (fderiv ℂ f) y - fderiv ℂ (fderiv ℂ f) x‖ ≤ (2/δ)^3*M*‖y-x‖ := by
  let U := ball (0:E) (R-δ)
  have ha (z) (hz : z ∈ U) := (hf z (ball_subset_ball (by linarith : R-δ ≤ R) hz)).fderiv
  have h₁ (z) (hz : z ∈ U) := chart_fderiv_bound hδ hf hb hz
  have ha' (z) (hz : z ∈ ball (0:E) (R-δ-δ)) :=
    (ha z (ball_subset_ball (by linarith : R-δ-δ ≤ R-δ) hz)).fderiv
  have h₂ (z) (hz : z ∈ ball (0:E) (R-δ-δ)) := chart_fderiv_bound hδ ha h₁ hz
  have hxy : R-3*δ ≤ R-δ-δ := by linarith
  constructor
  · apply (chart_variation hδ ha h₁ (ball_subset_ball hxy hx) (ball_subset_ball hxy hy)).trans_eq
    ring
  · apply (chart_variation hδ ha' h₂ (ball_subset_ball (by linarith : R-3*δ ≤ R-δ-δ-δ) hx)
        (ball_subset_ball (by linarith : R-3*δ ≤ R-δ-δ-δ) hy)).trans_eq
    ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
