import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StoppedParentCoordinates

/-! Exact complex gradient and Hessian rows in the physical parent coordinates.
All orders of the analytic chart agree with the real stationary tensors on
real columns. -/

noncomputable section
open Set Metric Complex Filter Finset
open scoped Topology ComplexOrder
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem analytic_tensor_right {𝕜 E F G : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G]
    (L : E →L[𝕜] F) {f : F → G} {x : E} (hf : AnalyticAt 𝕜 f (L x))
    {k : ℕ} (v : Fin k → E) :
    iteratedFDeriv 𝕜 k (f ∘ L) x v = iteratedFDeriv 𝕜 k f (L x) (fun j ↦ L (v j)) := by
  let U := {z | AnalyticAt 𝕜 f z}
  have ho : IsOpen U := isOpen_analyticAt _ _
  have hU : ContDiffOn 𝕜 k f U := fun z hz ↦ (show AnalyticAt 𝕜 f z from hz).contDiffAt.contDiffWithinAt
  have H := L.iteratedFDerivWithin_comp_right hU ho.uniqueDiffOn (ho.preimage L.continuous).uniqueDiffOn
    (x := x) (show L x ∈ U from hf) (i := k) le_rfl
  rw [iteratedFDerivWithin_of_isOpen k (ho.preimage L.continuous) (show x ∈ L ⁻¹' U from hf),
    iteratedFDerivWithin_of_isOpen k ho (show L x ∈ U from hf)] at H
  exact congrArg (fun T : ContinuousMultilinearMap 𝕜 (fun _ : Fin k ↦ E) G ↦ T v) H

theorem stopping_complex_real_tensor {n k : ℕ} (P : StoppingInput n) {x : Fin n → ℝ}
    (hx : ‖x‖ < (P.L:ℝ)) (v : Fin k → Fin n → ℝ) :
    iteratedFDeriv ℂ k P.f (realSlice x) (fun j ↦ realSlice (v j)) =
      (iteratedFDeriv ℝ k (realChartValue P.f) x v : ℂ) := by
  let L := realSliceMap n
  have ha := P.family.analytic (realSlice x) (mem_closedBall_zero_iff.mpr ((norm_realSlice_le x).trans hx.le))
  have hr : AnalyticAt ℝ P.f (L x) := ha.restrictScalars
  have hh := analytic_tensor_right L hr v
  have hd : ContDiffAt ℂ k P.f (L x) := ha.contDiffAt
  rw [← hd.restrictScalars_iteratedFDeriv (𝕜 := ℝ)] at hh
  have hnear : (P.f ∘ L) =ᶠ[𝓝 x] ofRealCLM ∘ realChartValue P.f := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)] with y hy
    change P.f (realSlice y)=((P.f (realSlice y)).re:ℂ)
    apply Complex.ext
    · rfl
    change (P.f (fun i ↦ (y i:ℂ))).im=0
    exact (Complex.nonneg_iff.mp (P.family.nonnegative y (mem_ball_zero_iff.mp hy).le)).2.symm
  have he := hnear.iteratedFDeriv (𝕜 := ℝ) k
  rw [he.eq_of_nhds,ofRealCLM.iteratedFDeriv_comp_left (analytic_realChartValue ha).contDiffAt (i := k) le_rfl] at hh
  exact hh.symm

theorem parentChart_tensor {n k : ℕ} (P : StoppingInput n) (a δ : ℝ) {x : Fin n → ℝ}
    (hx : ‖x‖ < (P.L:ℝ)) (V : RealFrame n) (i : Fin k → Fin n) :
    iteratedFDeriv ℂ k (parentChart P a δ x V) 0 (fun j ↦ realSlice (Pi.single (i j) 1)) =
      (((a^4)⁻¹*δ^k*frameJet P x V i:ℝ):ℂ) := by
  let g (z : Fin n → ℂ) := P.f (realSlice x+z)
  let L := parentChartMap δ V
  let S := (((a^4)⁻¹:ℝ):ℂ) • ContinuousLinearMap.id ℂ ℂ
  have ha := P.family.analytic (realSlice x) (mem_closedBall_zero_iff.mpr ((norm_realSlice_le x).trans hx.le))
  have hzero : L 0=0 := map_zero _
  have hg : AnalyticAt ℂ g (L 0) := (show AnalyticAt ℂ P.f (realSlice x+L 0) by simpa [hzero] using ha).comp
    (f := fun z ↦ realSlice x+z) (analyticAt_const.add analyticAt_id)
  let v (j : Fin k) := realSlice (Pi.single (i j) 1)
  have he := analytic_tensor_right L hg v
  simp only [hzero,g,iteratedFDeriv_comp_add_left,add_zero] at he
  change iteratedFDeriv ℂ k (S ∘ (g ∘ L)) 0 v = _
  rw [S.iteratedFDeriv_comp_left (hg.comp (L.analyticAt 0)).contDiffAt (i := k) le_rfl]
  change (((a^4)⁻¹:ℝ):ℂ)*iteratedFDeriv ℂ k (g ∘ L) 0 v = _
  rw [he]
  have hl (j) : L (v j)=(δ:ℂ) • realSlice (frameColumn V (i j)) := by
    change (δ:ℂ) • complexFrame V (realSlice (Pi.single (i j) 1))=_
    rw [complexFrame_real]; rfl
  simp only [hl,ContinuousMultilinearMap.map_smul_univ,Finset.prod_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  rw [stopping_complex_real_tensor P hx]
  unfold frameJet
  push_cast
  ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
