import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PositiveUnit
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Calculus.MeanValue

/-! Holomorphic square roots on disks, with the exact norm on the whole disk. -/

noncomputable section

open Set Metric
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- A nonvanishing analytic function on a disk has a holomorphic square root.
The primitive of its logarithmic derivative constructs a single branch throughout the disk. -/
theorem analytic_sqrt_disk {g : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hg : AnalyticOnNhd ℂ g (ball c R)) (hn : ∀ z ∈ ball c R, g z ≠ 0) :
    ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h (ball c R) ∧
      ∀ z ∈ ball c R, h z ^ 2 = g z ∧ ‖h z‖ ^ 2 = ‖g z‖ := by
  let B := ball c R
  have hc : c ∈ B := mem_ball_self hR
  have hd := hg.differentiableOn
  have hdlog : DifferentiableOn ℂ (fun z ↦ deriv g z / g z) B :=
    (hd.deriv isOpen_ball).div hd hn
  obtain ⟨L, hLc, hL⟩ := hdlog.isExactOn_ball.with_val_at c (Complex.log (g c))
  let u (z : ℂ) := g z * Complex.exp (-L z)
  have hu (z) (hz : z ∈ B) : HasDerivAt u 0 z := by
    have H := ((hg z hz).differentiableAt.hasDerivAt).mul ((hL z hz).neg.cexp)
    convert H using 1
    field_simp [hn z hz]
    <;> ring
  have huc : u c = 1 := by
    simp [u, hLc, Complex.exp_neg, Complex.exp_log (hn c hc), hn c hc]
  have hu1 (z) (hz : z ∈ B) : u z = 1 := by
    rw [← huc]
    exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c R).isPreconnected
      (fun w hw ↦ (hu w hw).differentiableAt.differentiableWithinAt)
      (fun w hw ↦ (hu w hw).deriv) hz hc
  let h (z : ℂ) := Complex.exp (L z / 2)
  have hs (z) (hz : z ∈ B) : h z ^ 2 = g z := by
    have H := hu1 z hz
    change g z * Complex.exp (-L z) = 1 at H
    rw [Complex.exp_neg, ← div_eq_mul_inv, div_eq_iff (Complex.exp_ne_zero _), one_mul] at H
    change Complex.exp (L z / 2) ^ 2 = g z
    rw [H, sq, ← Complex.exp_add, add_halves]
  refine ⟨h, ?_, fun z hz ↦ ⟨hs z hz, by rw [← norm_pow, hs z hz]⟩⟩
  apply DifferentiableOn.analyticOnNhd _ isOpen_ball
  intro z hz
  exact (((hL z hz).div_const 2).cexp).differentiableAt.differentiableWithinAt

/-- Wherever the value is positive real, either complex square root is real. -/
theorem square_im_zero_of_pos {w : ℂ} (hre : 0 < (w ^ 2).re) (him : (w ^ 2).im = 0) :
    w.im = 0 := by
  simp only [sq, Complex.mul_re, Complex.mul_im] at hre him
  rcases mul_eq_zero.mp (show w.re * w.im = 0 by linarith) with h | h
  · rw [h] at hre
    nlinarith [sq_nonneg w.im]
  · exact h

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
