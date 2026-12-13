import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ComplexLinkGraph

/-! The complex tangent of the physical stationary graph extends the real
tangent shear used in the volume-one flag frame. -/

noncomputable section
open Set Metric Complex Filter
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem ReductionLink.complexGraph_real {n : ℕ} {P : StoppingInput (n+1)} {T : StoppingInput n}
    (l : ReductionLink P T) {c B : ℝ} (hl : l.controlled c B) (hc : 0 < c)
    {x : Fin n → ℝ} (hx : ‖x‖ < l.S*l.ρ) : l.complexGraph (realSlice x)=(linkGraph l x:ℂ) := by
  have hS := P.threshold_pos.trans_le l.threshold_le
  have he : ((l.S⁻¹:ℝ):ℂ) • realSlice x=realSlice (l.S⁻¹ • x) := by ext i; simp [realSlice,smul_eq_mul]
  have h := (linkGraph_control l hl hc hx).2.2
  rw [complexGraph,he,← h,Complex.ofReal_div]
  field_simp [hS.ne']

theorem ReductionLink.complexGraph_tangent {n : ℕ} {P : StoppingInput (n+1)} {T : StoppingInput n}
    (l : ReductionLink P T) {c B : ℝ} (hl : l.controlled c B) (hc : 0 < c)
    {x : Fin n → ℝ} (hx : ‖x‖ < l.S*l.ρ) (v : Fin n → ℝ) :
    fderiv ℂ l.complexGraph (realSlice x) (realSlice v)=(fderiv ℝ (linkGraph l) x v:ℂ) := by
  have ha := (l.complexGraph_spec hl hc (by simpa only [norm_realSlice_eq] using hx : ‖realSlice x‖ < _)).1
  let D := fderiv ℂ l.complexGraph (realSlice x)
  let F (z : Fin n → ℝ) := l.complexGraph (realSlice z)
  let G (z : Fin n → ℝ) := ((linkGraph l z:ℝ):ℂ)
  have he : F =ᶠ[𝓝 x] G := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)] with z hz
    exact l.complexGraph_real hl hc (mem_ball_zero_iff.mp hz)
  have hd : HasFDerivAt F ((D.restrictScalars ℝ).comp (realSliceMap n)) x :=
    (ha.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp x (realSliceMap n).hasFDerivAt
  have hr : HasFDerivAt G (ofRealCLM.comp (fderiv ℝ (linkGraph l) x)) x :=
    ofRealCLM.hasFDerivAt.comp x (linkGraph_control l hl hc hx).1.differentiableAt.hasFDerivAt
  have H := hd.unique (hr.congr_of_eventuallyEq he)
  exact congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℂ ↦ L v) H

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
