import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledPlanarResidual
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FlatFiberJets

/-! Uniform hard gradient and Hessian control for the sampled objective after
the exact soft change of coordinates, on a disk shared by every stopped form. -/

noncomputable section
open Set Metric Complex
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def SampledPlanarResidual.normalizedObjective {h d : ℕ} {a δ c B R t H J M Q V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
    {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
    (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
    (v : (Fin 2 → ℂ) × (Fin (1+h) → ℂ)) := S.f ((packFlagProduct h).symm (S.I (packFlagProduct h v)))

theorem SampledPlanarResidual.hard_estimates {h d : ℕ} {a δ c B R t H J M Q V : ℝ} {ha : 0 < a}
    {hδ : 0 < δ} {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)}
    {P : StoppingInput (3+h)} (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
    (hR : 0 < R) (ht : 0 < t) (hM : 0 ≤ M) :
    let b := min R (t/8)
    let σ := P.r/a
    let g := S.normalizedObjective
    AnalyticOnNhd ℂ g (ball 0 b) ∧ (∀ z ∈ ball 0 b, ‖g z‖ ≤ M) ∧
    ‖fiberHessian g 0-diagonalHessian (1+h) 2‖ ≤ 1/8 ∧
    (∀ z, ‖z‖ ≤ b/4 → ‖fiberHessian g z-diagonalHessian (1+h) 2‖ ≤ M*σ+(16/b)^3*M*‖z‖) ∧
    ∀ x, ‖x‖ ≤ b/4 → ‖fiberGradient g (x,0)‖ ≤ (M+64*M/b^3)*(σ+‖x‖)^2 := by
  intro b σ g
  obtain ⟨C,hC,hI⟩ := S.inverse_flat
  obtain ⟨hz,hm⟩ := isometry_flat_chart (packFlagProduct h) norm_packFlagProduct S.inverse_analytic
    (fun z hz ↦ ⟨(S.inverse z hz).1,hI z hz⟩)
  obtain ⟨ha',hb,hg,hh,h₂⟩ := S.physical_jets
  obtain ⟨hb₀,hga,hgb,hg₀,hh₀,h₂'⟩ := flat_fiber_bounds_on_ball hR ht hC _ S.f hz hm ha' hb
  obtain ⟨hess,hgrad⟩ := fiber_jet_estimates hb₀ hM hM (div_nonneg P.threshold_pos.le ha.le) g hga hgb
    (hg₀ ▸ hg) (hh₀ ▸ hh.trans (min_le_left ..)) (fun u ↦ by
      change ‖hardGradientEval _ _ ((fderiv ℂ (fderiv ℂ (S.f ∘ _)) 0) (u,0))‖ ≤ _
      rw [h₂']
      exact h₂ u)
  exact ⟨hga,hgb,hh₀ ▸ hh.trans (min_le_right ..),hess,hgrad⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
