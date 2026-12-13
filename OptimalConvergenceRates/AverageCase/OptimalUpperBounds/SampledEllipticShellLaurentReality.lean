import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellLaurentTail

/-! # Reality of the signed Taylor remainder, including the tangent chord -/

noncomputable section
open Set Metric Complex Filter Finset
open scoped Topology ComplexOrder
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private theorem elliptic_axis_slope_real {F : ℂ × ℂ → ℂ} {a : ℂ} {r : ℝ} (hr : 0<r)
    (hF : AnalyticAt ℂ F (a,0)) (hre : ∀ x : ℝ, |x|<r → (F (a,x)).im=0) :
    ∀ x : ℝ, |x|<r → (axisSlope F (a,x)).im=0 := by
  intro x hx
  by_cases h : x=0
  · subst x
    let g (z : ℂ) := F (a,z)
    have hd : HasDerivAt g (deriv g 0) ((0:ℝ):ℂ) :=
      (hF.comp (f:=fun z : ℂ ↦ (a,z)) (analyticAt_const.prod analyticAt_id)).differentiableAt.hasDerivAt
    have hh := imCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) hd.comp_ofReal
    have he : (fun y : ℝ ↦ (g (y:ℂ)).im) =ᶠ[𝓝 0] fun _ ↦ 0 := by
      filter_upwards [ball_mem_nhds (0:ℝ) hr] with y hy
      exact hre y (by simpa [Real.norm_eq_abs] using mem_ball_zero_iff.mp hy)
    have hv : (deriv g 0).im=0 := hh.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq he)
    simpa only [axisSlope,Complex.ofReal_zero,dslope_same] using hv
  · have H := congrArg Complex.im (axisSlope_mul F (a,(x:ℂ)))
    have h₀ : (F (a,0)).im=0 := by simpa using hre 0 (by simpa using hr)
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,Complex.sub_im,
      hre x hx,h₀,sub_zero] at H
    exact (mul_eq_zero.mp H).resolve_left h

theorem elliptic_parent_laurent_tail_real (P : TaylorParent 2)
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt P.f p 0) (v w : ℂ) (hw : ‖w‖=1)
    {r B : ℝ} (hr : 0<r) (hL : ‖v‖+64*r≤(P.L:ℝ)/2) (hB : 0≤B)
    (h₅ : ∀ x : Fin 2 → ℝ, ‖x‖≤1 → |directionalCoeff p (realSlice x) 5| ≤ B)
    (q : ℝ) (hq : |q|<r) : (ellipticParentLaurentTail P p v (w,q)).im=0 := by
  let U := ellipticQuarticRemainder P p ∘ ellipticLaurentPlane v
  have hn : w≠0 := norm_ne_zero_iff.mp (hw.trans_ne one_ne_zero)
  have hi : ‖w⁻¹‖≤64 := by rw [norm_inv,hw]; norm_num
  have hw' : ‖w‖≤64 := by rw [hw]; norm_num
  have hL₀ : 0<(P.L:ℝ) := P.radius_pos
  have H (s : ℝ) (hs : |s|<r) : ‖ellipticLaurentPlane v (w,(s:ℂ))‖ ≤ ‖v‖+64*r :=
    (elliptic_laurent_plane_bound v w (s:ℂ) hw' hi).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hs.le) (by norm_num : (0:ℝ)≤64)))
  have hA : AnalyticAt ℂ U (w,0) :=
    ((elliptic_parent_quartic_error P hp (by positivity) hL hB h₅
      (by simpa using H 0 (by simpa using hr))).1).comp (elliptic_laurent_plane_analytic v hn)
  have hpos : ∀ᶠ x in 𝓝 (0 : Fin 2 → ℝ), (P.f (realSlice x)).im=0 := by
    filter_upwards [ball_mem_nhds (0 : Fin 2 → ℝ) hL₀] with x hx
    exact (Complex.nonneg_iff.mp (P.family.nonnegative x (mem_ball_zero_iff.mp hx).le)).2.symm
  have hU (s : ℝ) (hs : |s|<r) : (U (w,s)).im=0 := by
    let x := ellipticPlanePoint (v+(s:ℂ)*w)
    have he : ellipticLaurentPlane v (w,s)=realSlice x := elliptic_laurent_plane_real v w hw s
    have hx : ‖x‖≤P.L := by
      have hh := H s hs; rw [he,norm_realSlice_eq] at hh; linarith
    have hre := (Complex.nonneg_iff.mp (P.family.nonnegative x hx)).2.symm
    change (ellipticQuarticRemainder P p (ellipticLaurentPlane v (w,s))).im=0
    rw [he]
    simp only [ellipticQuarticRemainder,Complex.sub_im,Complex.im_sum,real_diagonal_taylor hp hpos,
      Finset.sum_const_zero,sub_zero]
    exact hre
  exact elliptic_axis_slope_real hr (analytic_axisSlope hA hA)
    (elliptic_axis_slope_real hr hA hU) q hq

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
