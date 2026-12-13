import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HardGradientGraph
import Mathlib.Analysis.Complex.RealDeriv

/-! The simultaneous stationary section of a real holomorphic objective
takes real hard values at real parameters. -/

noncomputable section
open Set Metric Complex Filter
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}

theorem fiberGradient_real {f : E × (Fin n → ℂ) → ℂ} {x : E} {z : Fin n → ℂ}
    (ha : AnalyticAt ℂ f (x,z)) {R : ℝ} (hz : ‖z‖ < R) (hz' : ∀ i, (z i).im=0)
    (hr : ∀ w : Fin n → ℂ, ‖w‖ < R → (∀ i, (w i).im=0) → (f (x,w)).im=0) :
    ∀ i, (fiberGradient f (x,z) i).im=0 := by
  intro i
  let L := ContinuousLinearMap.single ℂ (fun _ : Fin n ↦ ℂ) i
  let g (t : ℂ) := f (x,z+L t)
  have he : HasDerivAt g (fiberGradient f (x,z) i) ((0:ℝ):ℂ) := by
    have H := (hasDerivAt_const (0:ℂ) x).prodMk ((hasDerivAt_const (0:ℂ) z).add L.hasDerivAt)
    have h₀ : AnalyticAt ℂ f ((x,z+L 0) : E × (Fin n → ℂ)) := by simpa using ha
    simpa [g,fiberGradient,hardGradientEval,L,Function.comp_def] using h₀.differentiableAt.hasFDerivAt.comp_hasDerivAt (0:ℂ) H
  have hh := imCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) he.comp_ofReal
  have hN : ∀ᶠ t : ℝ in 𝓝 0, ‖z+L (t:ℂ)‖ < R := by
    have hcont : Continuous (fun t : ℝ ↦ ‖z+L (t:ℂ)‖) := by fun_prop
    exact hcont.continuousAt.eventually_lt_const (by simpa using hz)
  have hlocal : (fun t : ℝ ↦ (g (t:ℂ)).im) =ᶠ[𝓝 0] fun _ ↦ 0 := by
    filter_upwards [hN] with t ht
    apply hr _ ht
    intro j
    by_cases h : j=i <;> simp [L,Pi.single_apply,add_im,h,hz']
  exact hh.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq hlocal)

theorem real_fiber_gradient_graph [CompleteSpace E] {U X : Set E} (hU : IsOpen U) {R : ℝ} (hR : 0 < R)
    (f : E × (Fin n → ℂ) → ℂ) (ha : ∀ x ∈ U, ∀ z, ‖z‖ < 2*R → AnalyticAt ℂ f (x,z))
    (hr : ∀ x ∈ U, x ∈ X → ∀ z : Fin n → ℂ, ‖z‖ < 2*R → (∀ i, (z i).im=0) → (f (x,z)).im=0)
    (hstart : ∀ x ∈ U, ‖fiberGradient f (x,0)‖ ≤ R/2)
    (hh : ∀ x ∈ U, ∀ z ∈ closedBall 0 R, ‖fiberHessian f (x,z)-diagonalHessian n 2‖ ≤ 1) :
    ∃ G : E → (Fin n → ℂ), ∀ x ∈ U, ‖G x‖ ≤ 3*R/4 ∧ ‖G x‖ ≤ ‖fiberGradient f (x,0)‖ ∧
      fiberGradient f (x,G x)=0 ∧ AnalyticAt ℂ G x ∧
      (∀ z ∈ closedBall 0 R, fiberGradient f (x,z)=0 → z=G x) ∧ (x ∈ X → ∀ i, (G x i).im=0) := by
  have hb (z : Fin n → ℂ) (hz : z ∈ closedBall 0 R) : ‖z‖ < 2*R := (mem_closedBall_zero_iff.mp hz).trans_lt (by linarith)
  obtain ⟨G,hG⟩ := fiber_gradient_graph hU hR f (fun x hx z hz ↦ ha x hx z (hb z hz)) hstart hh
  refine ⟨G,fun x hx ↦ ?_⟩
  obtain ⟨hn,hb',hs,hga,hu,hfixed⟩ := hG x hx
  refine ⟨hn,hb',hs,hga,hu,fun hX ↦ ?_⟩
  let S := {z : Fin n → ℂ | ∀ i, (z i).im=0}
  have hc : IsClosed S := by
    simp only [S,setOf_forall]
    exact isClosed_iInter (fun i ↦ isClosed_eq (continuous_im.comp (continuous_apply i)) continuous_const)
  apply hfixed S hc (by intro i; simp)
  intro z hz hreal i
  have hi := fiberGradient_real (ha x hx z (hb z hz)) (hb z hz) hreal (hr x hx hX) i
  simp [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_im,mul_im,hreal i,hi]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
