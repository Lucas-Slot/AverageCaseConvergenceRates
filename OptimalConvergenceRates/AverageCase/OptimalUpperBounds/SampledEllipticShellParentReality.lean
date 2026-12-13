import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellLaurentReality
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellLaurentError
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellRealChordMinimum

/-! # The real global minimum of the complexified Taylor-parent chord -/

noncomputable section
open Set Metric Complex
open scoped ComplexConjugate
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_centered_error_real (P : TaylorParent 2)
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt P.f p 0) (c T k v w : ℂ)
    {R B : ℝ} (hR : 0<R) (hv : ‖v‖≤R) (hw : ‖w‖=1) (hL : ‖v‖+64*(200*R)≤(P.L:ℝ)/2)
    (hB : 0≤B) (h₅ : ∀ x : Fin 2 → ℝ, ‖x‖≤1 → |directionalCoeff p (realSlice x) 5| ≤ B)
    (q : ℝ) (hq : |q|≤8*R) : (ellipticParentChordError P p c T k v (w,q)).im=0 := by
  let b := -2*(v*conj w).re
  have Hb : |b|≤2*R := by
    dsimp only [b]
    rw [abs_mul,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (Complex.abs_re_le_norm _).trans (by simpa [norm_mul,hw] using hv)
  have His : |b+q|<200*R := (abs_add_le ..).trans_lt (by linarith only [Hb,hq,hR])
  have H := elliptic_parent_laurent_tail_real P hp v w hw (by positivity : 0<200*R) hL hB h₅ _ His
  change (ellipticParentLaurentTail P p v (w,((b+q:ℝ):ℂ))).im=0 at H
  rw [Complex.ofReal_add] at H
  change (ellipticLaurentChordError c T k v w q+
    ellipticParentLaurentTail P p v (w,ellipticLaurentShift v w+(q:ℂ))).im=0
  rw [Complex.add_im,elliptic_laurent_shift_real v hw,H,add_zero]
  simp only [ellipticLaurentChordError,elliptic_laurent_shift_real v hw,elliptic_laurent_term_real _ _ hw,
    ←Complex.ofReal_add,←Complex.ofReal_pow,←Complex.ofReal_mul,Complex.ofReal_im,Complex.add_im,
    Complex.mul_im,zero_mul,mul_zero,add_zero] <;> norm_num

/-- Every real angular parameter has the real global signed minimum selected by
the complex critical graph. Equality of critical points follows from uniqueness. -/
theorem elliptic_critical_graph_is_minimum (E : ℂ × ℂ → ℂ) (w g : ℂ) {R M : ℝ}
    (hR : 0<R) (hsmall : 4*M≤R^2)
    (hE : ∀ q ∈ closedBall (0:ℂ) R, AnalyticAt ℂ E (w,q) ∧ ‖E (w,q)‖≤M)
    (hre : ∀ q : ℝ, |q|≤R → (E (w,q)).im=0)
    (huniq : ∀ q∈closedBall (0:ℂ) R, 2*q+ellipticChordNormalDeriv E (w,q)=0 → q=g) :
    (g.re:ℂ)=g ∧ ∀ q : ℝ, |q|≤R → g.re^2+(E (w,g.re)).re≤q^2+(E (w,q)).re := by
  have H (q : ℝ) (hq : |q|≤R) : (q:ℂ) ∈ closedBall 0 R :=
    mem_closedBall_zero_iff.mpr (by simpa [Real.norm_eq_abs] using hq)
  obtain ⟨x,hx,hcrit,hmin⟩ := elliptic_real_chord_minimum hR hsmall (fun q ↦ E (w,q))
    (fun q hq ↦ (hE q hq).1.comp (analyticAt_const.prod analyticAt_id))
    (fun q hq ↦ (hE q (H q hq)).2) hre
  have hd := (elliptic_chord_normal_deriv (hE _ (H x hx.le)).1).deriv
  have hxg := huniq _ (H x hx.le) (hd ▸ hcrit)
  rw [←hxg]
  exact ⟨rfl,hmin⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
