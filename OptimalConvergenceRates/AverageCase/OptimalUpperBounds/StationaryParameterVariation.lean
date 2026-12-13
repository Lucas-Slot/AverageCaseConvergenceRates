import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HardGradientGraph

/-! Differentiating a stationary trace in its parameters. On the common
uniform implicit chart its Fréchet derivative equals the derivative with
the hard variables held fixed. -/

noncomputable section
open Set Metric Complex Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem fderiv_hard_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {k : ℕ}
    {f : E × (Fin k → ℂ) → ℂ} {z : E × (Fin k → ℂ)} (hs : fiberGradient f z = 0)
    (w : Fin k → ℂ) : fderiv ℂ f z (0,w) = 0 := by
  let L := (fderiv ℂ f z).comp (ContinuousLinearMap.inr ℂ E (Fin k → ℂ))
  have he (i : Fin k) : L (Pi.single i 1) = 0 := congrFun hs i
  have hw : w = ∑ i, w i • Pi.single i (1 : ℂ) := by
    ext1 j
    simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  change L w = 0
  rw [hw,map_sum]
  simp only [map_smul,he,smul_zero,sum_const_zero]

theorem stationary_trace_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {k : ℕ} (f : E × (Fin k → ℂ) → ℂ) (G : E → (Fin k → ℂ)) (x : E)
    (hf : DifferentiableAt ℂ f (x,G x)) (hG : DifferentiableAt ℂ G x)
    (hs : fiberGradient f (x,G x) = 0) :
    HasFDerivAt (fun y ↦ f (y,G y)) ((fderiv ℂ f (x,G x)).comp
      (ContinuousLinearMap.inl ℂ E (Fin k → ℂ))) x := by
  let L := fderiv ℂ f (x,G x)
  have he (w : Fin k → ℂ) : L (0,w) = 0 := fderiv_hard_eq_zero hs w
  have h := hf.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk hG.hasFDerivAt)
  convert h using 1
  · rfl
  · ext1 u
    change L (u,0) = L (u,fderiv ℂ G x u)
    rw [show (u,fderiv ℂ G x u) = (u,0)+(0,fderiv ℂ G x u) by simp,map_add,he,add_zero]

theorem stationary_parameter_section {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {k : ℕ} {U : Set E} (hU : IsOpen U) {R : ℝ} (hR : 0 < R)
    (f : E × (Fin k → ℂ) → ℂ) (ha : ∀ x ∈ U, ∀ z ∈ closedBall 0 R, AnalyticAt ℂ f (x,z))
    (hstart : ∀ x ∈ U, ‖fiberGradient f (x,0)‖ ≤ R/2)
    (hh : ∀ x ∈ U, ∀ z ∈ closedBall 0 R, ‖fiberHessian f (x,z)-diagonalHessian k 2‖ ≤ 1) :
    ∃ G : E → (Fin k → ℂ), ∀ x ∈ U, ‖G x‖ ≤ 3*R/4 ∧ AnalyticAt ℂ G x ∧
      (∀ z ∈ closedBall 0 R, fiberGradient f (x,z) = 0 → z = G x) ∧
      HasFDerivAt (fun y ↦ f (y,G y)) ((fderiv ℂ f (x,G x)).comp
        (ContinuousLinearMap.inl ℂ E (Fin k → ℂ))) x := by
  obtain ⟨G,hG⟩ := fiber_gradient_graph hU hR f ha hstart hh
  refine ⟨G,?_⟩
  intro x hx
  obtain ⟨hb,_,hs,hga,hu,_⟩ := hG x hx
  exact ⟨hb,hga,hu,stationary_trace_hasFDerivAt f G x
    (ha x hx _ (mem_closedBall_zero_iff.mpr (hb.trans (by linarith)))).differentiableAt hga.differentiableAt hs⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
