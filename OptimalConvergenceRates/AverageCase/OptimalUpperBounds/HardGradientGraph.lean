import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HardGraphHessian
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HardStationaryGraph

/-! A small perturbation of a scalar fiber Hessian gives a unique analytic
stationary section in all hard variables simultaneously. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}

def hardGradientEval (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (n : ℕ) :
    ((E × (Fin n → ℂ)) →L[ℂ] ℂ) →L[ℂ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.apply ℂ ℂ ((0,Pi.single i 1) : E × (Fin n → ℂ))

def fiberGradient (f : E × (Fin n → ℂ) → ℂ) (u : E × (Fin n → ℂ)) :=
  hardGradientEval E n (fderiv ℂ f u)

def fiberHessian (f : E × (Fin n → ℂ) → ℂ) (u : E × (Fin n → ℂ)) : ComplexHessian n :=
  (fderiv ℂ (fderiv ℂ f) u).bilinearComp (ContinuousLinearMap.inr ℂ E _) (ContinuousLinearMap.inr ℂ E _)

theorem diagonalHessian_axis (d : ℂ) (v : Fin n → ℂ) (i : Fin n) :
    diagonalHessian n d v (Pi.single i 1)=d*v i := by
  simp [diagonalHessian,ContinuousLinearMap.sum_apply,Pi.single_apply,smul_eq_mul,mul_ite]

theorem half_gradient_derivative {f : E × (Fin n → ℂ) → ℂ} {u : E × (Fin n → ℂ)}
    (ha : AnalyticAt ℂ f u) {ε : ℝ} (hε : 0 ≤ ε)
    (hh : ‖fiberHessian f u-diagonalHessian n 2‖ ≤ ε) :
    ‖ContinuousLinearMap.id ℂ _ -
      (fderiv ℂ (fun z ↦ (1/2:ℂ) • fiberGradient f z) u).comp (ContinuousLinearMap.inr ℂ E _)‖ ≤ ε/2 := by
  let L := ContinuousLinearMap.inr ℂ E (Fin n → ℂ)
  let A := hardGradientEval E n
  have hd := (A.hasFDerivAt.comp u ha.fderiv.differentiableAt.hasFDerivAt).const_smul (1/2:ℂ)
  change HasFDerivAt (fun z ↦ (1/2:ℂ) • fiberGradient f z) _ u at hd
  rw [hd.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ε/2*‖v‖)).mpr
  intro i
  let H := fiberHessian f u-diagonalHessian n 2
  let e : Fin n → ℂ := Pi.single i 1
  have he : ‖e‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr (by
    intro j
    by_cases hj : j=i <;> simp [e,Pi.single_apply,hj,Ne.symm])
  have h := ((H v).le_opNorm e).trans ((mul_le_mul ((H.le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hh (norm_nonneg _))) he (norm_nonneg _) (by positivity)).trans_eq (mul_one _))
  have heq : v i-(1/2:ℂ)*fiberHessian f u v e = (-1/2:ℂ)*(H v e) := by
    change v i-(1/2:ℂ)*fiberHessian f u v e = (-1/2:ℂ)*(fiberHessian f u v e-diagonalHessian n 2 v e)
    rw [diagonalHessian_axis]
    ring
  change ‖v i-(1/2:ℂ)*fiberHessian f u v e‖ ≤ _
  rw [heq,norm_mul]
  norm_num
  linarith

theorem fiber_gradient_graph [CompleteSpace E] {U : Set E} (hU : IsOpen U) {R : ℝ} (hR : 0 < R)
    (f : E × (Fin n → ℂ) → ℂ) (ha : ∀ x ∈ U, ∀ z ∈ closedBall 0 R, AnalyticAt ℂ f (x,z))
    (hstart : ∀ x ∈ U, ‖fiberGradient f (x,0)‖ ≤ R/2)
    (hh : ∀ x ∈ U, ∀ z ∈ closedBall 0 R, ‖fiberHessian f (x,z)-diagonalHessian n 2‖ ≤ 1) :
    ∃ G : E → (Fin n → ℂ), ∀ x ∈ U, ‖G x‖ ≤ 3*R/4 ∧ ‖G x‖ ≤ ‖fiberGradient f (x,0)‖ ∧
      fiberGradient f (x,G x)=0 ∧ AnalyticAt ℂ G x ∧
      (∀ z ∈ closedBall 0 R, fiberGradient f (x,z)=0 → z=G x) ∧
      ∀ S : Set (Fin n → ℂ), IsClosed S → 0 ∈ S →
        (∀ z ∈ closedBall 0 R, z ∈ S → z-(1/2:ℂ) • fiberGradient f (x,z) ∈ S) → G x ∈ S := by
  let F (z : E × (Fin n → ℂ)) := (1/2:ℂ) • fiberGradient f z
  have hn (z) : ‖F z‖=(1/2:ℝ)*‖fiberGradient f z‖ := by simp [F,norm_smul]
  obtain ⟨G,hG⟩ := hard_stationary_graph_closed hU hR F (fun x hx z hz ↦
    (analyticAt_const (v := (1/2:ℂ))).smul (((hardGradientEval E n).analyticAt _).comp (ha x hx z hz).fderiv))
    (fun x hx ↦ by rw [hn]; linarith [hstart x hx]) (fun x hx z hz ↦
      half_gradient_derivative (ha x hx z hz) zero_le_one (hh x hx z hz))
  refine ⟨G,fun x hx ↦ ?_⟩
  obtain ⟨hn₁,hn₂,hzero,hA,huniq,hclosed⟩ := hG x hx
  rw [hn] at hn₂
  refine ⟨hn₁,by linarith,?_,hA,fun z hz h ↦ huniq z hz (by simp [F,h]),hclosed⟩
  simpa [F] using hzero

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
