import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HardGradientGraph

/-! Derivatives of the centered hard slice after removing its value and
the reference quadratic sum of coordinate squares. -/

noncomputable section
open Set Metric Filter Complex Finset
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}

theorem diagonalHessian_apply (d : ℂ) (v w : Fin n → ℂ) :
    diagonalHessian n d v w=∑ i, d*v i*w i := by
  simp [diagonalHessian,ContinuousLinearMap.sum_apply,smul_eq_mul,mul_assoc]

theorem squareSum_deriv (v : Fin n → ℂ) :
    HasFDerivAt (fun z : Fin n → ℂ ↦ ∑ i, (z i)^2) (diagonalHessian n 2 v) v := by
  let L (i : Fin n) : (Fin n → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have H (i : Fin n) := (L i).hasFDerivAt (x := v) |>.pow 2
  have h := HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ H i)
  have he : diagonalHessian n 2 v = ∑ i, (2 • (L i) v^(2-1)) • L i := by
    ext1 w
    simp [L,diagonalHessian_apply,smul_eq_mul,mul_assoc]
  rw [he]
  exact h

theorem squareSum_hessian (v : Fin n → ℂ) :
    fderiv ℂ (fderiv ℂ (fun z : Fin n → ℂ ↦ ∑ i, (z i)^2)) v=diagonalHessian n 2 := by
  have h : fderiv ℂ (fun z : Fin n → ℂ ↦ ∑ i, (z i)^2)=diagonalHessian n 2 :=
    funext fun x ↦ (squareSum_deriv x).fderiv
  rw [h,ContinuousLinearMap.fderiv]

theorem affine_fiber_hessian {f : E × (Fin n → ℂ) → ℂ} (x : E) (z v : Fin n → ℂ)
    (ha : AnalyticAt ℂ f (x,z+v)) :
    fderiv ℂ (fderiv ℂ (fun y ↦ f (x,z+y))) v=fiberHessian f (x,z+v) := by
  let L := ContinuousLinearMap.inr ℂ E (Fin n → ℂ)
  let a : E × (Fin n → ℂ) := (x,z)
  have he (y : Fin n → ℂ) : a+L y=(x,z+y) := by simp [a,L]
  have h := (he v).symm ▸ ha
  have h' : AnalyticAt ℂ (fun q ↦ f (a+q)) (L v) := h.comp (analyticAt_const.add analyticAt_id)
  have hh : (fun q ↦ f (a+q)) ∘ L = fun y ↦ f (x,z+y) := funext fun y ↦ congrArg f (he y)
  ext p q
  have H := analytic_tensor_right L h' ![p,q]
  rw [hh,iteratedFDeriv_comp_add_left,he] at H
  simpa [iteratedFDeriv_two_apply,fiberHessian,L] using H

def centeredFiberError (f : E × (Fin n → ℂ) → ℂ) (x : E) (z v : Fin n → ℂ) :=
  f (x,z+v)-f (x,z)-∑ i, (v i)^2

theorem centeredFiberError_deriv {f : E × (Fin n → ℂ) → ℂ} (x : E) (z v : Fin n → ℂ)
    (ha : AnalyticAt ℂ f (x,z+v)) :
    fderiv ℂ (centeredFiberError f x z) v =
      (fderiv ℂ f (x,z+v)).comp (ContinuousLinearMap.inr ℂ E _) - diagonalHessian n 2 v := by
  let L := ContinuousLinearMap.inr ℂ E (Fin n → ℂ)
  have hi : HasFDerivAt (fun y : Fin n → ℂ ↦ (x,z+y)) L v :=
    (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_id v).const_add z)
  have hh := ((ha.differentiableAt.hasFDerivAt.comp v hi).sub_const (f (x,z))).sub (squareSum_deriv v)
  exact hh.fderiv

theorem centeredFiberError_stationary {f : E × (Fin n → ℂ) → ℂ} (x : E) (z : Fin n → ℂ)
    (ha : AnalyticAt ℂ f (x,z)) (hg : fiberGradient f (x,z)=0) :
    fderiv ℂ (centeredFiberError f x z) 0=0 := by
  rw [centeredFiberError_deriv x z 0 (by simpa using ha),add_zero,map_zero,sub_zero]
  ext1 v
  have hv : ∑ i, v i • (Pi.single i (1:ℂ) : Fin n → ℂ)=v := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply,smul_eq_mul,mul_ite]
  have h (i : Fin n) : fderiv ℂ f (x,z) (0,Pi.single i 1)=0 := congrFun hg i
  conv_lhs => rw [← hv]
  simp [map_sum,map_smul,h]

theorem centeredFiberError_hessian {f : E × (Fin n → ℂ) → ℂ} (x : E) (z v : Fin n → ℂ)
    (ha : AnalyticAt ℂ f (x,z+v)) :
    fderiv ℂ (fderiv ℂ (centeredFiberError f x z)) v = fiberHessian f (x,z+v)-diagonalHessian n 2 := by
  let g (w : Fin n → ℂ) := f (x,z+w)
  have han : AnalyticAt ℂ g v := ha.comp (f := fun y : Fin n → ℂ ↦ (x,z+y)) (analyticAt_const.prod (analyticAt_const.add analyticAt_id))
  have he : fderiv ℂ (centeredFiberError f x z) =ᶠ[𝓝 v] fun w ↦ fderiv ℂ g w-diagonalHessian n 2 w := by
    filter_upwards [(isOpen_analyticAt ℂ g).mem_nhds han] with w hw
    have H := ((hw.differentiableAt.hasFDerivAt.sub_const (f (x,z))).sub (squareSum_deriv w)).fderiv
    exact H
  rw [he.fderiv_eq,fderiv_fun_sub han.fderiv.differentiableAt (diagonalHessian n 2).differentiableAt,
    ContinuousLinearMap.fderiv,← affine_fiber_hessian x z v ha]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
