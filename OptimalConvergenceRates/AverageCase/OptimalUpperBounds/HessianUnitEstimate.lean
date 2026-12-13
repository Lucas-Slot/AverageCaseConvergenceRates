import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! A uniform quadratic approximation on complex fibers from control of the second derivative. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- At a fiber stationary point, keeping the Hessian within `δ` of `a` bounds the
error in the quadratic coefficient by `δ` throughout the disk. -/
theorem stationary_quadratic_remainder {f f₁ f₂ : ℂ → ℂ} {R δ : ℝ} {a : ℂ}
    (hδ : 0 ≤ δ) (hf : ∀ z ∈ ball 0 R, HasDerivAt f (f₁ z) z)
    (hf₁ : ∀ z ∈ ball 0 R, HasDerivAt f₁ (f₂ z) z) (hs : f₁ 0 = 0)
    (hc : ∀ z ∈ ball 0 R, ‖f₂ z - a‖ ≤ δ) (z : ℂ) (hz : z ∈ ball 0 R) :
    ‖f z - f 0 - (a/2)*z^2‖ ≤ δ*‖z‖^2 := by
  let B := closedBall (0 : ℂ) ‖z‖
  have hB : B ⊆ ball 0 R := closedBall_subset_ball (mem_ball_zero_iff.mp hz)
  have h₀ : (0 : ℂ) ∈ B := mem_closedBall_self (norm_nonneg _)
  have hz' : z ∈ B := mem_closedBall_zero_iff.mpr le_rfl
  let g (t : ℂ) := f₁ t - a*t
  have hg (t) (ht : t ∈ B) : HasDerivAt g (f₂ t - a) t := by
    simpa only [g, Pi.sub_def, id_eq, mul_one] using (hf₁ t (hB ht)).sub ((hasDerivAt_id t).const_mul a)
  have H (t) (ht : t ∈ B) : ‖g t‖ ≤ δ*‖z‖ := by
    have H₁ := (convex_closedBall (0 : ℂ) ‖z‖).norm_image_sub_le_of_norm_deriv_le
      (fun t ht ↦ (hg t ht).differentiableAt) (fun t ht ↦ (hg t ht).deriv ▸ hc t (hB ht)) h₀ ht
    have hg₀ : g 0 = 0 := by simp [g,hs]
    rw [hg₀, sub_zero, sub_zero] at H₁
    exact H₁.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp ht) hδ)
  let u (t : ℂ) := f t - (a/2)*t^2
  have hu (t) (ht : t ∈ B) : HasDerivAt u (g t) t := by
    convert (hf t (hB ht)).sub (((hasDerivAt_id t).pow 2).const_mul (a/2)) using 1
    · funext y
      simp [u,Pi.sub_apply]
    · simp [g]
      ring
  have hu₀ : u 0 = f 0 := by simp [u]
  have H₂ := (convex_closedBall (0 : ℂ) ‖z‖).norm_image_sub_le_of_norm_deriv_le
    (fun t ht ↦ (hu t ht).differentiableAt) (fun t ht ↦ (hu t ht).deriv ▸ H t ht) h₀ hz'
  rw [hu₀, sub_zero] at H₂
  convert H₂ using 1 <;> first | congr 1 <;> dsimp [u] <;> ring | ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
