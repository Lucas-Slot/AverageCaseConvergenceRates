import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FlatChartDerivatives
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StationaryFiberRadius

/-! The exact soft tilt coordinates preserve the central jets needed to
solve the hard stationary equations on a uniform product disk. -/

noncomputable section
open Set Metric
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem flat_fiber_bounds_on_ball {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {R S C M : ℝ} (hR : 0 < R) (hS : 0 < S) (hC : 0 ≤ C)
    (I : E × (Fin k → ℂ) → E × (Fin k → ℂ)) (f : E × (Fin k → ℂ) → ℂ)
    (hI : AnalyticOnNhd ℂ I (ball 0 R))
    (hIb : ∀ z ∈ ball 0 R, ‖I z‖ ≤ 8*‖z‖ ∧ ‖I z-z‖ ≤ C*‖z‖^5)
    (hf : AnalyticOnNhd ℂ f (ball 0 S)) (hb : ∀ z ∈ ball 0 S, ‖f z‖ ≤ M) :
    let T := min R (S/8)
    0 < T ∧ AnalyticOnNhd ℂ (f ∘ I) (ball 0 T) ∧ (∀ z ∈ ball 0 T, ‖(f ∘ I) z‖ ≤ M) ∧
      fiberGradient (f ∘ I) 0 = fiberGradient f 0 ∧ fiberHessian (f ∘ I) 0 = fiberHessian f 0 ∧
      fderiv ℂ (fderiv ℂ (f ∘ I)) 0 = fderiv ℂ (fderiv ℂ f) 0 := by
  intro T
  have hT : 0 < T := lt_min hR (by positivity)
  have hmap (z) (hz : z ∈ ball 0 T) : z ∈ ball 0 R ∧ I z ∈ ball 0 S := by
    have hr := ball_subset_ball (min_le_left .. : T ≤ R) hz
    have hs := (mem_ball_zero_iff.mp hz).trans_le (min_le_right .. : T ≤ S/8)
    exact ⟨hr,mem_ball_zero_iff.mpr (by linarith only [(hIb z hr).1,hs])⟩
  have hg (z) (hz : z ∈ ball 0 T) : AnalyticAt ℂ (f ∘ I) z :=
    (hf _ (hmap z hz).2).comp (hI _ (hmap z hz).1)
  obtain ⟨p,hp⟩ := hg 0 (mem_ball_self hT)
  obtain ⟨q,hq⟩ := hf 0 (mem_ball_self hS)
  have hh {j : ℕ} (hj : j < 5) := flat_chart_taylor_jets hR hS hC hI hIb hf hb hp hq hj
  obtain ⟨h₁,h₂⟩ := first_two_derivatives_of_diagonal_rows hp hq (hh (by decide : 1 < 5)) (hh (by decide : 2 < 5))
  exact ⟨hT,hg,fun z hz ↦ hb _ (hmap z hz).2,
    by simp only [fiberGradient,h₁],by simp only [fiberHessian,h₂],h₂⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
