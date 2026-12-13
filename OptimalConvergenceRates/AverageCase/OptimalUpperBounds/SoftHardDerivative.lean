import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FiberJetEstimates
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FlatChartDerivatives

/-! The mixed derivative comes from a Cauchy estimate on the target disk
of the original affine chart. The flat soft inverse preserves this jet. -/

noncomputable section
open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem soft_hard_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    (f : E × (Fin n → ℂ) → ℂ) {A σ : ℝ} (hA : 0 ≤ A) (hσ : 0 < σ)
    (hf : ∀ u ∈ ball 0 σ, AnalyticAt ℂ f (u,0))
    (hgrad : ∀ u ∈ ball 0 σ, ‖fiberGradient f (u,0)‖ ≤ A*σ^2) :
    ∀ x : E, ‖hardGradientEval E n ((fderiv ℂ (fderiv ℂ f) 0) (x,0))‖ ≤ (4*A)*σ*‖x‖ := by
  let L := ContinuousLinearMap.inl ℂ E (Fin n → ℂ)
  let H := hardGradientEval E n
  let g (x : E) := fiberGradient f (x,0)
  have he (x : E) (hx : x ∈ ball 0 σ) : HasFDerivAt g
      (H.comp ((fderiv ℂ (fderiv ℂ f) (x,0)).comp L)) x :=
    H.hasFDerivAt.comp x ((hf x hx).fderiv.differentiableAt.hasFDerivAt.comp x L.hasFDerivAt)
  have ha (x : E) (hx : x ∈ ball 0 σ) : AnalyticAt ℂ g x :=
    (H.analyticAt _).comp (f := fun u ↦ fderiv ℂ f (L u)) (by exact ((hf x hx).fderiv).comp (f := L) (L.analyticAt x))
  have hd := chart_fderiv_bound (by positivity : 0 < σ/2) ha hgrad (z := 0) (mem_ball_self (by linarith))
  rw [(he 0 (mem_ball_self hσ)).fderiv] at hd
  have hc : 2*(A*σ^2)/(σ/2)=4*A*σ := by field_simp <;> ring
  rw [hc] at hd
  intro x
  exact ((H.comp ((fderiv ℂ (fderiv ℂ f) (0,0)).comp L)).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right hd (norm_nonneg x))

theorem flat_fiber_jets {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    {f g : E × (Fin n → ℂ) → ℂ}
    {p q : FormalMultilinearSeries ℂ (E × (Fin n → ℂ)) ℂ}
    (hp : HasFPowerSeriesAt f p 0) (hq : HasFPowerSeriesAt g q 0)
    (h₁ : ∀ v, p 1 (fun _ ↦ v) = q 1 (fun _ ↦ v))
    (h₂ : ∀ v, p 2 (fun _ ↦ v) = q 2 (fun _ ↦ v)) :
    fiberGradient f 0=fiberGradient g 0 ∧ fiberHessian f 0=fiberHessian g 0 ∧
      ∀ x : E, hardGradientEval E n ((fderiv ℂ (fderiv ℂ f) 0) (x,0))=
        hardGradientEval E n ((fderiv ℂ (fderiv ℂ g) 0) (x,0)) := by
  obtain ⟨hg,hh⟩ := first_two_derivatives_of_diagonal_rows hp hq h₁ h₂
  simp only [fiberGradient,fiberHessian,hg,hh,true_and,implies_true]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
