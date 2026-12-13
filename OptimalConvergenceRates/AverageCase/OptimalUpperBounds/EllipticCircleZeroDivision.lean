import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticCircleOuterFactor

/-! Division of the analytic circle trace by a reciprocal-conjugate pair of
zeros. A zero on the fixed circle is removed twice by real minimality. The
quotient remains nonnegative on the circle. -/

noncomputable section

open Set Metric Complex Filter
open scoped ComplexConjugate ComplexOrder Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private def circleArc (a z : ℂ) := a*(1+I*z)/(1-I*z)

private theorem circleArc_real (a : ℂ) (t : ℝ) : ‖circleArc a t‖ = ‖a‖ := by
  have he : 1-I*(t : ℂ) = conj (1+I*(t : ℂ)) := by simp [sub_eq_add_neg]
  have hn : 1+I*(t : ℂ) ≠ 0 := by
    intro h
    simpa [Complex.mul_re] using congrArg Complex.re h
  rw [circleArc,norm_div,norm_mul,he,Complex.norm_conj,mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hn)]

private theorem circleArc_ne {a : ℂ} (ha : a ≠ 0) {t : ℝ} (ht : t ≠ 0) : circleArc a t ≠ a := by
  intro h
  have hn : 1-I*(t : ℂ) ≠ 0 := by
    intro H
    simpa [Complex.mul_re] using congrArg Complex.re H
  have H := mul_left_cancel₀ ha ((div_eq_iff hn).mp h)
  have he := congrArg Complex.im H
  simp [Complex.mul_im] at he
  exact ht (by linarith)

private theorem circleArc_deriv (a : ℂ) : HasDerivAt (circleArc a) (a*(2*I)) 0 := by
  have hd := (hasDerivAt_id' (0 : ℂ)).const_mul I
  have H := ((hd.const_add 1).const_mul a).div (hd.const_sub 1) (by simp)
  change HasDerivAt ((fun y ↦ a*(1+I*y)) / fun y ↦ 1-I*y) (a*(2*I)) 0
  convert H using 1 <;> (try simp) <;> ring

private theorem circleArc_tendsto (a : ℂ) :
    Tendsto (fun t : ℝ ↦ circleArc a t) (𝓝[≠] 0) (𝓝 a) := by
  have H := (circleArc_deriv a).continuousAt.comp (f := Complex.ofReal)
    (by simpa using continuous_ofReal.continuousAt (x := (0 : ℝ)))
  simpa [Function.comp_def, circleArc] using H.tendsto.mono_left
    (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))

/-- Boundary values on the unit circle determine an analytic function on a
connected annular neighborhood. -/
theorem elliptic_circle_unique {f g : ℂ → ℂ} {U : Set ℂ} (hU : IsPreconnected U)
    (h₁ : 1 ∈ U) (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (he : ∀ z : ℂ, ‖z‖ = 1 → f z = g z) : EqOn f g U := by
  apply hf.eqOn_of_preconnected_of_mem_closure hg hU h₁
  apply mem_closure_of_tendsto (circleArc_tendsto 1)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact ⟨he _ ((circleArc_real 1 t).trans norm_one), circleArc_ne one_ne_zero ht⟩

theorem elliptic_deriv_zero_on_circle {f : ℂ → ℂ} {a : ℂ} (ha : ‖a‖ = 1)
    (hf : AnalyticAt ℂ f a) (hn : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ f z) (hz : f a = 0) : deriv f a = 0 := by
  have he : circleArc a 0 = a := by simp [circleArc]
  have hA : AnalyticAt ℂ (circleArc a) 0 := (analyticAt_const.mul (analyticAt_const.add
    (analyticAt_const.mul analyticAt_id))).div (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) (by simp)
  have hc : AnalyticAt ℂ (f ∘ circleArc a) 0 := (he.symm ▸ hf).comp hA
  have hzero := deriv_zero_of_nonneg_real_neighborhood (f := f ∘ circleArc a) (x := 0)
    (by simpa only [Complex.ofReal_zero] using hc)
    (Eventually.of_forall (fun t ↦ hn (circleArc a t) ((circleArc_real a t).trans ha)))
    (by simpa only [Complex.ofReal_zero, Function.comp_apply, he] using hz)
  have hd := (he.symm ▸ hf.differentiableAt.hasDerivAt).comp 0 (circleArc_deriv a)
  have hzero' : deriv (f ∘ circleArc a) 0 = 0 := by simpa only [Complex.ofReal_zero] using hzero
  have heq : deriv f a*(a*(2*I))=0 := by simpa only [he] using hd.deriv.symm.trans hzero'
  exact (mul_eq_zero.mp heq).resolve_right (mul_ne_zero (norm_ne_zero_iff.mp (ha.trans_ne one_ne_zero)) (by simp))

def ellipticCircleDivisor (a z : ℂ) : ℂ := (z-a)*(z⁻¹-conj a)

theorem ellipticCircleDivisor_real (a : ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    ellipticCircleDivisor a z = ((‖z-a‖^2 : ℝ) : ℂ) := by
  rw [ellipticCircleDivisor,Complex.inv_eq_conj hz,←map_sub,Complex.mul_conj']
  push_cast
  rfl

theorem elliptic_remove_circle_pair {U : Set ℂ} (hU : sphere (0 : ℂ) 1 ⊆ U)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) (hn : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ f z)
    {a : ℂ} (ha : a ≠ 0) (hfa : f a = 0) (hfb : f (conj a)⁻¹ = 0) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g U ∧ (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ g z) ∧
      ∀ z : ℂ, z ≠ 0 → ellipticCircleDivisor a z*g z = f z := by
  let b := (conj a)⁻¹
  let f₁ := dslope f a
  have hca : conj a ≠ 0 := (map_ne_zero _).mpr ha
  have he₁ (z : ℂ) : (z-a)*f₁ z = f z := sub_smul_dslope_of_zero hfa z
  have hzb : f₁ b = 0 := by
    by_cases h : b = a
    · have he := congrArg norm h
      change ‖(conj a)⁻¹‖ = ‖a‖ at he
      rw [norm_inv,Complex.norm_conj] at he
      have hh := inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)
      rw [he] at hh
      have hu : ‖a‖=1 := by nlinarith only [hh,norm_nonneg a]
      rw [h]
      change dslope f a a=0
      rw [dslope_same]
      exact elliptic_deriv_zero_on_circle hu (hf a (hU (by simpa [mem_sphere] using hu))) hn hfa
    · exact (mul_eq_zero.mp ((he₁ b).trans hfb)).resolve_left (sub_ne_zero.mpr h)
  let f₂ := dslope f₁ b
  let g (z : ℂ) := -(conj a)⁻¹*z*f₂ z
  have hg : AnalyticOnNhd ℂ g U := fun z hz ↦ (analyticAt_const.mul analyticAt_id).mul
    (analyticAt_dslope_disk (analyticAt_dslope_disk (hf z hz)))
  have he (z : ℂ) (hz : z ≠ 0) : ellipticCircleDivisor a z*g z = f z := by
    have H : (z-b)*f₂ z=f₁ z := sub_smul_dslope_of_zero hzb z
    calc _ = (z-a)*((z-b)*f₂ z) := by dsimp [ellipticCircleDivisor,g,b]; field_simp [hz,hca] <;> ring
         _ = _ := by rw [H,he₁]
  have hpos {z : ℂ} (hz : ‖z‖ = 1) (hza : z ≠ a) : 0 ≤ g z := by
    have H := he z (norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero))
    rw [ellipticCircleDivisor_real a hz] at H
    have hs : 0 < ‖z-a‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hza))
    have hc : (((‖z-a‖^2 : ℝ)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    calc 0 ≤ (((‖z-a‖^2)⁻¹ : ℝ) : ℂ)*f z := mul_nonneg (Complex.zero_le_real.mpr (inv_nonneg.mpr hs.le)) (hn z hz)
         _ = g z := by rw [←H,Complex.ofReal_inv,←mul_assoc,inv_mul_cancel₀ hc,one_mul]
  refine ⟨g,hg,?_,he⟩
  intro z hz
  by_cases hza : z = a
  · subst z
    have hga := (hg a (hU (by simpa [mem_sphere] using hz))).continuousAt
    have hlim := hga.tendsto.comp (circleArc_tendsto a)
    have hh : ∀ᶠ t : ℝ in 𝓝[≠] 0, 0 ≤ g (circleArc a t) := by
      filter_upwards [self_mem_nhdsWithin] with t ht using hpos ((circleArc_real a t).trans hz) (circleArc_ne ha ht)
    apply Complex.nonneg_iff.mpr
    refine ⟨ge_of_tendsto (continuous_re.continuousAt.tendsto.comp hlim) (hh.mono (fun _ hw ↦ (Complex.nonneg_iff.mp hw).1)),?_⟩
    exact tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds (continuous_im.continuousAt.tendsto.comp hlim)
      (hh.mono (fun _ hw ↦ (Complex.nonneg_iff.mp hw).2))
  · exact hpos hz hza

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
