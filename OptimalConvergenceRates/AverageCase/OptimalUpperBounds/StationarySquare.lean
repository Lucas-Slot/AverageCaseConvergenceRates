import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.AnalyticAxisDivision
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HessianUnitEstimate
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PositiveUnit

/-! Uniform analytic Morse splitting on a straightened stationary graph. -/

noncomputable section

open Set Metric Filter Complex
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- On a product chart where the zero section is stationary, a single analytic
square splits off throughout the working disk. A fixed Hessian bound controls
the factor even as its displacement tends to zero. -/
theorem analytic_stationary_square {U : Set E} {f : E × ℂ → ℂ} {R a δ : ℝ}
    (hR : 0 < R) (hδ : 0 ≤ δ) (hcurv : δ < a/2)
    (hf : ∀ x ∈ U, ∀ z ∈ ball 0 R, AnalyticAt ℂ f (x,z))
    (hstat : ∀ x ∈ U, deriv (fun z : ℂ ↦ f (x,z)) 0 = 0)
    (hess : ∀ x ∈ U, ∀ z ∈ ball 0 R, ‖deriv (deriv (fun t : ℂ ↦ f (x,t))) z - (a : ℂ)‖ ≤ δ) :
    ∃ h : E × ℂ → ℂ, ∀ x ∈ U, ∀ z ∈ ball 0 R, AnalyticAt ℂ h (x,z) ∧
      f (x,z) = f (x,0) + h (x,z)^2 ∧ ‖h (x,z)‖^2 ≤ (a/2+δ)*‖z‖^2 ∧
      (z.im = 0 → (f (x,z)).im = (f (x,0)).im → (h (x,z)).im = 0) := by
  let V := U ×ˢ ball (0 : ℂ) R
  let Q := axisSlope (axisSlope f)
  have hz₀ : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
  have h₁ (x) (hx : x ∈ U) (t) (ht : t ∈ ball 0 R) : AnalyticAt ℂ (axisSlope f) (x,t) :=
    analytic_axisSlope (hf x hx t ht) (hf x hx 0 hz₀)
  have hQ (v) (hv : v ∈ V) : AnalyticAt ℂ Q v :=
    analytic_axisSlope (h₁ v.1 hv.1 v.2 hv.2) (h₁ v.1 hv.1 0 hz₀)
  have he (x) (hx : x ∈ U) (z : ℂ) : z^2 * Q (x,z) = f (x,z)-f (x,0) := by
    have H := axisSlope_mul (axisSlope f) (x,z)
    change z * Q (x,z) = axisSlope f (x,z) - axisSlope f (x,0) at H
    rw [show axisSlope f (x,0) = 0 by simpa [axisSlope] using hstat x hx, sub_zero] at H
    rw [sq, mul_assoc, H]
    exact axisSlope_mul f (x,z)
  have hc' (x) (hx : x ∈ U) (z : ℂ) (hz : z ∈ ball 0 R) (hz' : z ≠ 0) :
      ‖Q (x,z) - (a : ℂ)/2‖ ≤ δ := by
    let F (t : ℂ) := f (x,t)
    have hF (t) (ht : t ∈ ball 0 R) : AnalyticAt ℂ F t :=
      (hf x hx t ht).comp (f := fun u : ℂ ↦ (x,u)) (analyticAt_const.prod analyticAt_id)
    have H := stationary_quadratic_remainder hδ (fun t ht ↦ (hF t ht).differentiableAt.hasDerivAt)
      (fun t ht ↦ (hF t ht).deriv.differentiableAt.hasDerivAt) (hstat x hx) (hess x hx) z hz
    have eq : F z - F 0 - (a:ℂ)/2*z^2 = (Q (x,z)-(a:ℂ)/2)*z^2 := by
      change f (x,z) - f (x,0) - _ = _
      rw [← he x hx z]
      ring
    rw [eq, norm_mul, norm_pow] at H
    exact le_of_mul_le_mul_right H (sq_pos_of_pos (norm_pos_iff.mpr hz'))
  have hc (v) (hv : v ∈ V) : ‖Q v - (a:ℂ)/2‖ ≤ δ := by
    obtain ⟨x,z⟩ := v
    obtain ⟨hx,hz⟩ := hv
    by_cases hz' : z = 0
    · subst z
      have hh : ContinuousAt (fun t : ℂ ↦ ‖Q (x,t) - (a:ℂ)/2‖) 0 :=
        (((hQ _ ⟨hx,hz₀⟩).continuousAt.comp (continuous_const.prodMk continuous_id).continuousAt).sub
          continuousAt_const).norm
      apply le_of_tendsto (hh.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ))))
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hz₀)]
        with t ht ht'
      exact hc' x hx t ht' ht
    · exact hc' x hx z hz hz'
  have ha (v) (hv : v ∈ V) : 0 < (Q v).re := by
    have hh := (abs_le.mp ((Complex.abs_re_le_norm _).trans (hc v hv))).1
    simp only [sub_re, div_ofNat_re, ofReal_re] at hh
    linarith
  obtain ⟨u,hu,hs,hn,hr⟩ := analytic_sqrt_unit hQ ha
  refine ⟨fun v ↦ v.2*u v, ?_⟩
  intro x hx z hz
  have hV : (x,z) ∈ V := ⟨hx,hz⟩
  refine ⟨analyticAt_snd.mul (hu _ hV), ?_, ?_, ?_⟩
  · rw [mul_pow, hs _ hV, he x hx z]
    ring
  · rw [norm_mul, mul_pow, hn _ hV, mul_comm]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hh := norm_add_le (Q (x,z) - (a:ℂ)/2) ((a:ℂ)/2)
    have ha₀ : 0 ≤ a := by linarith
    simp only [sub_add_cancel, norm_div, norm_real, Real.norm_of_nonneg ha₀] at hh
    norm_num at hh
    linarith [hc _ hV]
  · intro hzR hfR
    by_cases hz' : z = 0
    · simp [hz']
    have hQr : (Q (x,z)).im = 0 := by
      have hh : Q (x,z) = (f (x,z)-f (x,0))/z^2 :=
        (eq_div_iff (pow_ne_zero _ hz')).mpr ((mul_comm ..).trans (he x hx z))
      simp [hh, div_im, sub_im, hfR, sq, mul_im, hzR]
    simp [mul_im, hzR, hr _ hV hQr]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
