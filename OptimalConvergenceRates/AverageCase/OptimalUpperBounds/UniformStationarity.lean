import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.AnalyticSplit
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ChartDerivativeBounds

/-! Uniform fiber estimates from the first two derivatives at the chart center. -/

noncomputable section

open Set Metric Complex Filter
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

def verticalDerivative (f : E × ℂ → ℂ) (p : E × ℂ) := fderiv ℂ f p (0,1)

private theorem analytic_vertical {f : E × ℂ → ℂ} {p : E × ℂ} (hf : AnalyticAt ℂ f p) :
    AnalyticAt ℂ (verticalDerivative f) p :=
  ((ContinuousLinearMap.apply ℂ ℂ ((0,1) : E × ℂ)).analyticAt _).comp hf.fderiv

private theorem vertical_bound {f : E × ℂ → ℂ} {R δ M : ℝ} (hδ : 0 < δ)
    (hf : ∀ z ∈ ball 0 R, AnalyticAt ℂ f z)
    (hb : ∀ z ∈ ball 0 R, ‖f z‖ ≤ M) {z : E × ℂ} (hz : z ∈ ball 0 (R-δ)) :
    ‖verticalDerivative f z‖ ≤ 2*M/δ := by
  apply ((fderiv ℂ f z).le_opNorm _).trans
  simpa only [Prod.norm_def,norm_zero,norm_one,max_eq_right zero_le_one,mul_one] using
    chart_fderiv_bound hδ hf hb hz

theorem second_vertical {f : E × ℂ → ℂ} {R : ℝ}
    (hf : ∀ z ∈ ball 0 R, AnalyticAt ℂ f z) {x : E} {t : ℂ} (ht : (x,t) ∈ ball 0 R) :
    deriv (deriv (fun z : ℂ ↦ f (x,z))) t = verticalDerivative (verticalDerivative f) (x,t) := by
  have he : deriv (fun z : ℂ ↦ f (x,z)) =ᶠ[𝓝 t] fun z ↦ verticalDerivative f (x,z) := by
    have H := (continuous_const.prodMk continuous_id).continuousAt (isOpen_ball.mem_nhds ht)
    filter_upwards [H] with u hu
    exact chart_fiber_deriv (hf _ hu).differentiableAt
  exact he.deriv_eq.trans (chart_fiber_deriv (analytic_vertical (hf _ ht)).differentiableAt)

/-- On a unit chart of amplitude `M`, a positive vertical Hessian at the origin and a
small first derivative give the start and curvature bounds of the scalar splitting
theorem throughout a fixed smaller product domain. -/
theorem uniform_stationary_tests {f : E × ℂ → ℂ} {M R ρ a : ℝ}
    (hf : ∀ z ∈ ball 0 1, AnalyticAt ℂ f z) (hb : ∀ z ∈ ball 0 1, ‖f z‖ ≤ M)
    (hR : 0 < R) (hρ : 0 < ρ) (hr : ρ ≤ R) (hsmall : R ≤ 1/4)
    (h₁ : ‖verticalDerivative f 0‖ ≤ a*R/32)
    (h₂ : verticalDerivative (verticalDerivative f) 0 = (a:ℂ))
    (hgrad : 64*M*ρ ≤ a*R/32) (hcurv : 512*M*R ≤ a/4) :
    (∀ x ∈ ball (0:E) ρ, ‖deriv (fun z : ℂ ↦ f (x,z)) 0‖ ≤ a*R/16) ∧
    (∀ x ∈ ball (0:E) ρ, ∀ z ∈ ball (0:ℂ) R,
      ‖deriv (deriv (fun t : ℂ ↦ f (x,t))) z - (a:ℂ)‖ ≤ a/4) := by
  let V := verticalDerivative f
  let W := verticalDerivative V
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb 0 (mem_ball_self zero_lt_one))
  have hV (z : E × ℂ) (hz : z ∈ ball 0 (3/4:ℝ)) : AnalyticAt ℂ V z :=
    analytic_vertical (hf z (ball_subset_ball (by norm_num) hz))
  have hVB (z : E × ℂ) (hz : z ∈ ball 0 (3/4:ℝ)) : ‖V z‖ ≤ 8*M := by
    apply (vertical_bound (by norm_num : (0:ℝ) < 1/4) hf hb (by norm_num; exact mem_ball_zero_iff.mp hz)).trans_eq
    ring
  have hW (z : E × ℂ) (hz : z ∈ ball 0 (1/2:ℝ)) : AnalyticAt ℂ W z :=
    analytic_vertical (hV z (ball_subset_ball (by norm_num) hz))
  have hWB (z : E × ℂ) (hz : z ∈ ball 0 (1/2:ℝ)) : ‖W z‖ ≤ 64*M := by
    apply (vertical_bound (by norm_num : (0:ℝ) < 1/4) hV hVB (by norm_num; exact mem_ball_zero_iff.mp hz)).trans_eq
    ring
  have hmem {x : E} {z : ℂ} (hx : x ∈ ball 0 ρ) (hz : z ∈ ball 0 R) : ‖(x,z)‖ < R :=
    max_lt (lt_of_lt_of_le (mem_ball_zero_iff.mp hx) hr) (mem_ball_zero_iff.mp hz)
  constructor
  · intro x hx
    have h := hmem hx (mem_ball_self hR : (0:ℂ) ∈ ball 0 R)
    rw [chart_fiber_deriv (hf _ (mem_ball_zero_iff.mpr (by linarith))).differentiableAt]
    have H := chart_variation (by norm_num : (0:ℝ) < 1/4) hV hVB
      (x := 0) (by norm_num [mem_ball_zero_iff]) (y := (x,0)) (mem_ball_zero_iff.mpr (by linarith))
    simp only [sub_zero,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)] at H
    change ‖V (x,0)‖ ≤ _
    have hh := norm_add_le (V (x,0)-V 0) (V 0)
    rw [sub_add_cancel] at hh
    linarith [mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hx).le (by positivity : 0 ≤ 64*M)]
  · intro x hx z hz
    have h := hmem hx hz
    rw [second_vertical hf (mem_ball_zero_iff.mpr (by linarith)), ← h₂]
    have H := chart_variation (by norm_num : (0:ℝ) < 1/4) hW hWB
      (x := 0) (by norm_num [mem_ball_zero_iff]) (y := (x,z)) (mem_ball_zero_iff.mpr (by linarith))
    simp only [sub_zero] at H
    change ‖W (x,z)-W 0‖ ≤ _
    linarith [mul_le_mul_of_nonneg_left h.le (by positivity : 0 ≤ 512*M)]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
