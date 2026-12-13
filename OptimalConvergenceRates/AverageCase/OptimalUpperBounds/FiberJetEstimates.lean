import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StationaryFiberSquares
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ParentGradientVariation

/-! Uniform control of the hard Hessian and of the hard gradient along the
soft slice from their jets at the origin and one outer holomorphic bound. -/

noncomputable section
open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}

theorem hardGradientEval_bound (L : (E × (Fin n → ℂ)) →L[ℂ] ℂ) : ‖hardGradientEval E n L‖ ≤ ‖L‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  apply (L.le_opNorm ((0,Pi.single i 1) : E × (Fin n → ℂ))).trans
  apply mul_le_of_le_one_right (norm_nonneg _)
  apply max_le (by simp) ((pi_norm_le_iff_of_nonneg zero_le_one).mpr ?_)
  intro j
  by_cases h : j=i <;> simp [Pi.single_apply,h,Ne.symm]

theorem fiberHessian_variation (f : E × (Fin n → ℂ) → ℂ) (z : E × (Fin n → ℂ)) :
    ‖fiberHessian f z-fiberHessian f 0‖ ≤ ‖fderiv ℂ (fderiv ℂ f) z-fderiv ℂ (fderiv ℂ f) 0‖ := by
  let D := fderiv ℂ (fderiv ℂ f) z-fderiv ℂ (fderiv ℂ f) 0
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  change ‖D (0,v) (0,w)‖ ≤ _
  have h := ((D (0,v)).le_opNorm (0,w)).trans (mul_le_mul_of_nonneg_right (D.le_opNorm (0,v)) (norm_nonneg (0,w)))
  simpa only [Prod.norm_mk, norm_zero,max_eq_right (norm_nonneg _)] using h

theorem fiber_jet_estimates {R M A σ : ℝ} (hR : 0 < R) (hM : 0 ≤ M) (hA : 0 ≤ A) (hσ : 0 ≤ σ)
    (f : E × (Fin n → ℂ) → ℂ) (hf : AnalyticOnNhd ℂ f (ball 0 R)) (hb : ∀ z ∈ ball 0 R, ‖f z‖ ≤ M)
    (hg : ‖fiberGradient f 0‖ ≤ A*σ^2) (hh : ‖fiberHessian f 0-diagonalHessian n 2‖ ≤ A*σ)
    (hmix : ∀ x : E, ‖hardGradientEval E n ((fderiv ℂ (fderiv ℂ f) 0) (x,0))‖ ≤ A*σ*‖x‖) :
    (∀ z : E × (Fin n → ℂ), ‖z‖ ≤ R/4 →
      ‖fiberHessian f z-diagonalHessian n 2‖ ≤ A*σ+(16/R)^3*M*‖z‖) ∧
    ∀ x : E, ‖x‖ ≤ R/4 →
      ‖fiberGradient f (x,0)‖ ≤ (A+64*M/R^3)*(σ+‖x‖)^2 := by
  constructor
  · intro z hz
    have H := (chart_derivative_variation (by positivity : 0 < R/8) hf hb (x := 0) (y := z)
      (mem_ball_self (by linarith)) (mem_ball_zero_iff.mpr (by linarith))).2
    rw [sub_zero,show 2/(R/8)=16/R by ring] at H
    exact (norm_sub_le_norm_sub_add_norm_sub _ (fiberHessian f 0) _).trans
      ((add_le_add ((fiberHessian_variation f z).trans H) hh).trans_eq (add_comm ..))
  · intro x hx
    let S : NNReal := ⟨R/2,by positivity⟩
    have hS : 0 < S := by change 0 < R/2; positivity
    have hS' : (S:ℝ)=R/2 := rfl
    have ha (z : E × (Fin n → ℂ)) (hz : z ∈ closedBall 0 S) : z ∈ ball 0 R :=
      mem_ball_zero_iff.mpr (by linarith only [mem_closedBall_zero_iff.mp hz,hS',hR])
    have hd (z : E × (Fin n → ℂ)) (hz : z ∈ closedBall 0 S) : ‖fderiv ℂ f z‖ ≤ 8*M/R :=
      (chart_fderiv_bound (by positivity : 0 < R/4) hf hb (mem_ball_zero_iff.mpr (by
        linarith only [mem_closedBall_zero_iff.mp hz,hS',hR]))).trans_eq (by ring)
    let L := hardGradientEval E n
    let v : E × (Fin n → ℂ) := (x,0)
    have hv : ‖v‖=‖x‖ := by simp [v,Prod.norm_def]
    let g := fderiv ℂ f
    let Z := g v-(g 0+(fderiv ℂ g 0) v)
    have hZ := chart_linear_error hS (fun z hz ↦ (hf z (ha z hz)).fderiv) hd v
      (by rw [hv,hS']; linarith)
    change ‖Z‖ ≤ _ at hZ
    have he : fiberGradient f v=fiberGradient f 0+L ((fderiv ℂ g 0) v)+L Z := by
      simp only [fiberGradient,L,Z,g,map_add,map_sub]; abel

    have h₁' : ‖fiberGradient f v‖ ≤ (‖fiberGradient f 0‖+‖L ((fderiv ℂ g 0) v)‖)+‖L Z‖ := by
      rw [he]; exact (norm_add_le ..).trans (add_le_add (norm_add_le ..) le_rfl)
    rw [hv,hS'] at hZ
    have htail : 2*(8*M/R)/(R/2)^2=64*M/R^3 := by ring
    rw [htail] at hZ
    have hB : 0 ≤ 64*M/R^3 := by positivity
    have hcross := mul_nonneg (mul_nonneg hB hσ) (norm_nonneg x)
    nlinarith only [h₁',hg,hmix x,(hardGradientEval_bound Z).trans hZ,
      mul_nonneg (mul_nonneg hA hσ) (norm_nonneg x),mul_nonneg hA (sq_nonneg ‖x‖),
      mul_nonneg hB (sq_nonneg σ),hcross]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
