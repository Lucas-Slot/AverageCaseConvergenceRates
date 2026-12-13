import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.LiftedFrameJets

/-! Quantitative positivity of the Hessian on the newly eliminated axis
at the physical lifted witness. -/

noncomputable section

open Set Metric Complex Filter
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem scalar_fiber_hessian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : ℝ × E → ℝ} {t : ℝ} {x : E} (hf : AnalyticAt ℝ F (t,x)) :
    deriv (deriv (fun u : ℝ ↦ F (u,x))) t = fderiv ℝ (fderiv ℝ F) (t,x) (1,0) (1,0) := by
  let Z (u : ℝ) := (u,x)
  have hZ (u : ℝ) : HasDerivAt Z (1,0) u := (hasDerivAt_id' u).prodMk (hasDerivAt_const u x)
  have he : deriv (fun u ↦ F (u,x)) =ᶠ[𝓝 t] fun u ↦ fderiv ℝ F (u,x) (1,0) := by
    filter_upwards [(hZ t).continuousAt.tendsto.eventually hf.eventually_analyticAt] with u hu
    exact (hu.differentiableAt.hasFDerivAt.comp_hasDerivAt u (hZ u)).deriv
  rw [he.deriv_eq]
  let e := ContinuousLinearMap.apply ℝ ℝ ((1:ℝ),(0:E))
  exact (e.hasFDerivAt.comp_hasDerivAt t (hf.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt t (hZ t))).deriv

theorem scaled_real_second {g : ℂ → ℂ} {t S : ℝ} (hS : 0 < S) (hg : AnalyticAt ℂ g ((t/S:ℝ):ℂ)) :
    deriv (deriv (fun u : ℝ ↦ S^4*(g ((u/S:ℝ):ℂ)).re)) t = S^2*(deriv (deriv g) ((t/S:ℝ):ℂ)).re := by
  have hmap : ContinuousAt (fun u : ℝ ↦ ((u/S:ℝ):ℂ)) t := by fun_prop
  have he : deriv (fun u : ℝ ↦ S^4*(g ((u/S:ℝ):ℂ)).re) =ᶠ[𝓝 t]
      fun u ↦ S^4*((deriv g ((u/S:ℝ):ℂ)).re*(1/S)) := by
    filter_upwards [hmap.tendsto.eventually hg.eventually_analyticAt] with u hu
    exact ((hu.differentiableAt.hasDerivAt.real_of_complex.comp u ((hasDerivAt_id' u).div_const S)).const_mul (S^4)).deriv
  rw [he.deriv_eq]
  have h := ((hg.deriv.differentiableAt.hasDerivAt.real_of_complex.comp t ((hasDerivAt_id' t).div_const S)).mul_const (1/S)).const_mul (S^4)
  simp only [Function.comp_apply] at h
  rw [h.deriv]
  field_simp [hS.ne']

theorem ReductionLink.hard_curvature {n : ℕ} {P : StoppingInput (n+1)} {T : StoppingInput n}
    (l : ReductionLink P T) {c B : ℝ} (hl : l.controlled c B) (hc : 0 < c)
    {x : Fin n → ℝ} (hx : ‖x‖ ≤ (T.L:ℝ)) (W : RealFrame n) :
    let V := l.liftFrame x W
    let y := l.liftPoint x
    let H := (splitFrameScale n)^2 * frameJet P y V (secondAxes (Fin.last n) (Fin.last n))
    (3/4:ℝ)*l.a*l.S^2 ≤ H ∧ H ≤ (5/4:ℝ)*l.a*l.S^2 := by
  intro V y H
  have hS := P.threshold_pos.trans_le l.threshold_le
  have hρ := hc.trans_le hl.1
  have hx' : ‖x‖ < l.S*l.ρ := by rw [l.child_radius] at hx; nlinarith [mul_pos hS hρ]
  let w := realSlice (l.S⁻¹ • x)
  have hw : w ∈ ball 0 l.ρ := by
    rw [mem_ball_zero_iff,show ‖w‖ = _ from norm_realSlice_eq _,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hS.le)]
    calc _ < l.S⁻¹*(l.S*l.ρ) := mul_lt_mul_of_pos_left hx' (inv_pos.mpr hS)
         _ = _ := by field_simp
  let t := linkGraph l x
  let g (v : ℂ) := normalizedResidual P.f l.S (rotatedSplitChart l.rotation (w,v))
  let F := realChartValue P.f ∘ realSplitChart l.rotation
  have hgraph := (linkGraph_control l hl hc hx').2.2
  have hspec := l.reduction.spec w hw
  have hg : AnalyticAt ℂ g ((t/l.S:ℝ):ℂ) := by
    have hz : ((t/l.S:ℝ):ℂ) = l.reduction.graph w := hgraph
    rw [hz]
    apply (l.reduction.normalized_analytic _ _).comp
      ((rotatedSplitChart l.rotation).analyticAt _ |>.comp (f := fun z : ℂ ↦ (w,z)) (analyticAt_const.prod analyticAt_id))
    rw [mem_closedBall_zero_iff]
    apply (rotatedSplitChart_bound ..).trans
    have hw' := (mem_ball_zero_iff.mp hw).le
    have ht := hspec.1
    change max ‖w‖ ‖l.reduction.graph w‖/8 ≤ _
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<8)).mpr
    exact max_le (by linarith [l.inner_le,l.outer_le]) (by linarith [l.outer_le])
  have hid : (fun u : ℝ ↦ F (u,x))=(fun u : ℝ ↦ l.S^4*(g ((u/l.S:ℝ):ℂ)).re) := by
    funext u
    exact (normalized_real_split P.f hS l.rotation u x).symm
  have hval : H=l.S^2*(deriv (deriv g) ((t/l.S:ℝ):ℂ)).re := by
    have hh := l.split_frame_tensor hl hc hx W (secondAxes (Fin.last n) (Fin.last n))
    rw [iteratedFDeriv_two_apply] at hh
    change H=_ at hh
    simp only [secondAxes,firstAxis,Fin.cons_zero,Fin.cons_one,splitColumn_last] at hh
    have haf := (link_real_stationary l hl hc hx').2.1
    exact hh.trans ((scalar_fiber_hessian (F := F) (t := t) (x := x) haf).symm.trans (by rw [hid]; exact scaled_real_second hS hg))
  rw [hval,hgraph]
  have he := abs_le.mp ((abs_re_le_norm _).trans hspec.2.2.2.2.1)
  simp only [sub_re,ofReal_re] at he
  change -(l.a/4) ≤ (deriv (deriv g) (l.reduction.graph w)).re-l.a ∧ (deriv (deriv g) (l.reduction.graph w)).re-l.a ≤ l.a/4 at he
  constructor
  · have hh := mul_le_mul_of_nonneg_left he.1 (sq_nonneg l.S)
    linarith
  · have hh := mul_le_mul_of_nonneg_left he.2 (sq_nonneg l.S)
    linarith

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
