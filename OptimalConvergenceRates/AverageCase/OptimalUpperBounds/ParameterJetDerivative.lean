import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ParentChartTensors
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Logic.Equiv.Fin.Rotate

/-! The derivative in a coefficient parameter of a true spatial jet at
a fixed center is the spatial jet of the first parameter variation. -/

noncomputable section
open Set Filter Complex
open scoped Topology ContDiff
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem analytic_tensor_commute {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {x : E} (hf : AnalyticAt ℂ f x) {k : ℕ} (v : Fin k → E) (w : E) :
    fderiv ℂ (fun y ↦ iteratedFDeriv ℂ k f y v) x w =
      iteratedFDeriv ℂ k (fun y ↦ fderiv ℂ f y w) x v := by
  let L := ContinuousLinearMap.apply ℂ ℂ w
  have ha : ContDiffAt ℂ ω f x := hf.contDiffAt
  have hd : DifferentiableAt ℂ (iteratedFDeriv ℂ k f) x :=
    (ha.iteratedFDeriv_right (m := ω) (by simp)).differentiableAt (by simp)
  have he := hd.iteratedFDeriv_succ_apply_left' (m := Fin.cons w v)
  have hs := ha.iteratedFDeriv_comp_perm (Fin.cons w v) (finRotate (k+1))
  have hr := iteratedFDeriv_succ_apply_right (𝕜 := ℂ) (f := f) (x := x) (Fin.snoc v w)
  rw [←show Fin.snoc v w = (Fin.cons w v) ∘ finRotate (k+1) from Fin.snoc_eq_cons_rotate v w] at hs
  rw [Fin.cons_zero,Fin.tail_cons] at he
  rw [Fin.init_snoc,Fin.snoc_last] at hr
  change _ = iteratedFDeriv ℂ k (L ∘ fderiv ℂ f) x v
  rw [L.iteratedFDeriv_comp_left hf.fderiv.contDiffAt (i := k) le_rfl]
  exact he.symm.trans (hs.symm.trans hr)

theorem slice_spatial_tensor {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup X] [NormedSpace ℂ X] {f : E × X → ℂ} {p : E} {x : X}
    (hf : AnalyticAt ℂ f (p,x)) {k : ℕ} (v : Fin k → X) :
    iteratedFDeriv ℂ k (fun z ↦ f (p,z)) x v =
      iteratedFDeriv ℂ k f (p,x) (fun i ↦ (0,v i)) := by
  let L := ContinuousLinearMap.inr ℂ E X
  let b : E × X := (p,0)
  let g (u : E × X) := f (b+u)
  have hpt (z : X) : b+L z = (p,z) := by ext <;> simp [b,L]
  have hg : AnalyticAt ℂ g (L x) := (show AnalyticAt ℂ f (b+L x) by rw [hpt]; exact hf).comp
    (f := fun u ↦ b+u) (analyticAt_const.add analyticAt_id)
  have H := analytic_tensor_right L hg v
  have he : g ∘ L = fun z ↦ f (p,z) := funext fun z ↦ congrArg f (hpt z)
  rw [he] at H
  simp only [g,iteratedFDeriv_comp_add_left,hpt] at H
  simpa [L] using H

theorem parameter_jet_differentiable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup X] [NormedSpace ℂ X] {f : E × X → ℂ} {p : E} {x : X}
    (hf : AnalyticAt ℂ f (p,x)) {k : ℕ} (v : Fin k → X) :
    DifferentiableAt ℂ (fun a ↦ iteratedFDeriv ℂ k (fun z ↦ f (a,z)) x v) p := by
  let u (i : Fin k) : E × X := (0,v i)
  let g (b : E × X) := iteratedFDeriv ℂ k f b u
  have hd : DifferentiableAt ℂ g (p,x) :=
    ((hf.contDiffAt (n := ω)).iteratedFDeriv_right (m := ω) (by simp)).differentiableAt
      (by simp) |>.continuousMultilinear_apply_const u
  have hnear : (fun a ↦ iteratedFDeriv ℂ k (fun z ↦ f (a,z)) x v) =ᶠ[𝓝 p] fun a ↦ g (a,x) := by
    have H := (isOpen_analyticAt ℂ f).preimage (continuous_id.prodMk (continuous_const (y := x)))
    filter_upwards [H.mem_nhds hf] with a ha
    exact slice_spatial_tensor ha v
  exact (hd.comp (f := fun a : E ↦ (a,x)) p (differentiableAt_id.prodMk (differentiableAt_const _))).congr_of_eventuallyEq hnear

theorem parameter_jet_derivative {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup X] [NormedSpace ℂ X] {f : E × X → ℂ} {p : E} {x : X}
    (hf : AnalyticAt ℂ f (p,x)) {k : ℕ} (v : Fin k → X) (w : E) :
    fderiv ℂ (fun a ↦ iteratedFDeriv ℂ k (fun z ↦ f (a,z)) x v) p w =
      iteratedFDeriv ℂ k (fun z ↦ fderiv ℂ f (p,z) (w,0)) x v := by
  let u (i : Fin k) : E × X := (0,v i)
  let g (b : E × X) := iteratedFDeriv ℂ k f b u
  let L := ContinuousLinearMap.apply ℂ ℂ ((w,0) : E × X)
  have hh : AnalyticAt ℂ (L ∘ fderiv ℂ f) (p,x) := (L.analyticAt _).comp hf.fderiv
  have hd : DifferentiableAt ℂ g (p,x) :=
    ((hf.contDiffAt (n := ω)).iteratedFDeriv_right (m := ω) (by simp)).differentiableAt
      (by simp) |>.continuousMultilinear_apply_const u
  have hnear : (fun a ↦ iteratedFDeriv ℂ k (fun z ↦ f (a,z)) x v) =ᶠ[𝓝 p] fun a ↦ g (a,x) := by
    have H := (isOpen_analyticAt ℂ f).preimage (continuous_id.prodMk (continuous_const (y := x)))
    filter_upwards [H.mem_nhds hf] with a ha
    exact slice_spatial_tensor ha v
  rw [hnear.fderiv_eq]
  have hpx : HasFDerivAt (fun a : E ↦ (a,x)) (ContinuousLinearMap.inl ℂ E X) p :=
    (hasFDerivAt_id p).prodMk (hasFDerivAt_const x p)
  have HG := hd.hasFDerivAt.comp (f := fun a : E ↦ (a,x)) p hpx
  rw [show fderiv ℂ (fun a ↦ g (a,x)) p = _ from HG.fderiv]
  change fderiv ℂ g (p,x) (w,0) = _
  exact (analytic_tensor_commute hf u (w,0)).trans (slice_spatial_tensor hh v).symm

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
