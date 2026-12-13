import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealStationaryReduction

/-! Exact transport of the first three physical tensors in a stationary
reduction link, together with a uniform bound on the graph slope. -/

noncomputable section

open Set Metric Complex Filter
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem link_graph_tensors {n : ℕ} {P : StoppingInput (n+1)} {T : StoppingInput n}
    (l : ReductionLink P T) {c B : ℝ} (hl : l.controlled c B) (hc : 0 < c)
    {x : Fin n → ℝ} (hx : ‖x‖ < l.S*l.ρ) :
    let F := realChartValue P.f ∘ realSplitChart l.rotation
    let Z := stationaryEmbedding (linkGraph l)
    let L := stationaryTangent (linkGraph l) x
    let b := realChartValue T.f
    (∀ u, fderiv ℝ F (Z x) u = fderiv ℝ b x u.2) ∧
    (∀ w u, fderiv ℝ (fderiv ℝ F) (Z x) (L w) u = fderiv ℝ (fderiv ℝ b) x w u.2) ∧
    ∀ v w s, fderiv ℝ (fderiv ℝ (fderiv ℝ F)) (Z x) (L v) (L w) (L s) =
      fderiv ℝ (fderiv ℝ (fderiv ℝ b)) x v w s := by
  intro F Z L b
  let U := ball (0 : Fin n → ℝ) (l.S*l.ρ)
  have hU : IsOpen U := isOpen_ball
  have hxU : x ∈ U := mem_ball_zero_iff.mpr hx
  have hg : AnalyticOnNhd ℝ (linkGraph l) U := fun y hy ↦ (linkGraph_control l hl hc (mem_ball_zero_iff.mp hy)).1
  have hf (y) (hy : y ∈ U) : AnalyticAt ℝ F (Z y) := (link_real_stationary l hl hc (mem_ball_zero_iff.mp hy)).2.1
  have hs (y) (hy : y ∈ U) (t : ℝ) : fderiv ℝ F (Z y) (t,0) = 0 :=
    (link_real_stationary l hl hc (mem_ball_zero_iff.mp hy)).2.2 t
  have he : F ∘ Z =ᶠ[𝓝 x] b := by
    filter_upwards [hU.mem_nhds hxU] with y hy
    exact (link_real_stationary l hl hc (mem_ball_zero_iff.mp hy)).1
  refine ⟨fun u ↦ ?_,fun w u ↦ ?_,fun v w s ↦ ?_⟩
  · rw [← he.fderiv_eq (𝕜 := ℝ)]
    exact stationary_gradient_row (hg x hxU).differentiableAt (hf x hxU).differentiableAt (hs x hxU) u
  · rw [← (he.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]
    exact stationary_hessian_row hU hg hf hs hxU w u
  · rw [← ((he.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]
    exact stationary_cubic_tangent hU hg hf hs hxU v w s

theorem linkGraph_slope {n : ℕ} {P : StoppingInput (n+1)} {T : StoppingInput n}
    (l : ReductionLink P T) {c B : ℝ} (hl : l.controlled c B) (hc : 0 < c)
    {x : Fin n → ℝ} (hx : ‖x‖ ≤ (l.S*l.ρ)/2) (v : Fin n → ℝ) (hv : ‖v‖ ≤ 1) :
    |fderiv ℝ (linkGraph l) x v| ≤ 2/c := by
  have hS := P.threshold_pos.trans_le l.threshold_le
  have hρ := hc.trans_le hl.1
  let g (z : Fin n → ℂ) := (l.S:ℂ)*l.reduction.graph (((l.S⁻¹:ℝ):ℂ) • z)
  have hz' (z : Fin n → ℂ) (hz : z ∈ ball 0 (l.S*l.ρ)) :
      ((l.S⁻¹:ℝ):ℂ) • z ∈ ball 0 l.ρ := by
    rw [mem_ball_zero_iff,norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hS.le)]
    calc _ < l.S⁻¹*(l.S*l.ρ) := mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) (inv_pos.mpr hS)
         _ = _ := by field_simp
  have ha (z) (hz : z ∈ ball 0 (l.S*l.ρ)) : AnalyticAt ℂ g z :=
    analyticAt_const.mul ((l.reduction.spec _ (hz' z hz)).2.2.1.comp
      (f := fun z : Fin n → ℂ ↦ ((l.S⁻¹:ℝ):ℂ) • z) (by fun_prop))
  have hb (z) (hz : z ∈ ball 0 (l.S*l.ρ)) : ‖g z‖ ≤ l.S*(3*l.R/16) := by
    dsimp only [g]
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hS.le]
    exact mul_le_mul_of_nonneg_left (l.reduction.spec _ (hz' z hz)).1 hS.le
  have he : realChartValue g = linkGraph l := by
    funext y
    have harg : ((l.S⁻¹:ℝ):ℂ) • realSlice y = realSlice (l.S⁻¹ • y) := by ext i <;> simp [realSlice,smul_eq_mul]
    simp only [realChartValue,g,harg,Complex.mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,linkGraph]
  let δ := (l.S*l.ρ)/4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hx' : ‖x‖ < l.S*l.ρ-(1:ℕ)*δ := by dsimp [δ]; nlinarith [mul_pos hS hρ]
  have H := realSlice_tensor_bound hδ ha hb hx' (fun _ : Fin 1 ↦ v) (fun _ ↦ hv)
  change |iteratedFDeriv ℝ 1 (realChartValue g) x (fun _ ↦ v)| ≤ _ at H
  rw [he,iteratedFDeriv_one_apply] at H
  apply H.trans
  rw [pow_one]
  change 2/(l.S*l.ρ/4)*(l.S*(3*l.R/16)) ≤ 2/c
  field_simp [hS.ne',hρ.ne',hc.ne']
  nlinarith [l.outer_le,mul_nonneg (sub_nonneg.mpr hl.1) hS.le,
    mul_le_mul_of_nonneg_right l.outer_le hc.le,mul_pos hS hc]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
