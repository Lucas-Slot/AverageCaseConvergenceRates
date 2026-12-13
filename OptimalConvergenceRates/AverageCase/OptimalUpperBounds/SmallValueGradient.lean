import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PositiveTaylorTest
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.DiskReflection

/-! A small value for a nonnegative analytic fiber forces the small starting
gradient needed by the uniform stationary split. -/

noncomputable section

open Set Metric Complex Finset
open scoped ComplexConjugate ComplexOrder Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem small_value_gradient {f : ℂ → ℂ} {M t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/4)
    (hf : AnalyticOnNhd ℂ f (ball 0 1)) (hn : NonnegativeDiameter f 1)
    (hb : ∀ z ∈ ball 0 1, ‖f z‖ ≤ M) :
    ‖deriv f 0‖ ≤ (f 0).re/t + 8*M*t := by
  have hz : (0:ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb _ hz)
  obtain ⟨p,hp⟩ := hf 0 hz
  have hr : (deriv f 0).im = 0 := by
    have H := (diskReflect_eq zero_lt_one hf hn).eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
    have hd := (hf 0 hz).differentiableAt.hasDerivAt.conj_conj
    rw [map_zero] at hd
    exact conj_eq_iff_im.mp (hd.congr_of_eventuallyEq H.symm).deriv.symm
  have he : ‖deriv f 0‖ = |(deriv f 0).re| := by
    have hh : (((deriv f 0).re:ℝ):ℂ) = deriv f 0 := by apply Complex.ext <;> simp [hr]
    exact (congrArg norm hh).symm.trans (by simp [Real.norm_eq_abs])
  let R : NNReal := 1/2
  have hR : 0 < R := by norm_num [R]
  have hsub : closedBall (0:ℂ) R ⊆ ball 0 1 := closedBall_subset_ball (by norm_num [R])
  have HH (u : ℝ) (hu : |u| ≤ 1/4) : 0 ≤ (f 0).re + (deriv f 0).re*u + 8*M*u^2 := by
    have hlt : (u:ℂ) ∈ ball 0 1 := by rw [mem_ball_zero_iff,norm_real,Real.norm_eq_abs]; linarith
    have hh := directional_taylor_control hp hR
      (fun z hz ↦ (hf z (hsub hz)).differentiableAt.differentiableWithinAt) (fun z hz ↦ hb z (hsub hz)) (u:ℂ)
    have hn' := (Complex.nonneg_iff.mp (hn u hlt)).1
    simp only [R,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat, norm_real, Real.norm_eq_abs] at hh
    have h := geometric_taylor_remainder (hh.2 (by linarith)) hM (by positivity)
      (by linarith : |u|/(1/2:ℝ) ≤ 1/2) hh.1 2
    have h' := (abs_le.mp ((Complex.abs_re_le_norm _).trans h)).2
    have he₁ : (p 1 (fun _ ↦ (u:ℂ))).re = u * (deriv f 0).re := by
      rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, pow_one, smul_eq_mul, hp.deriv]
      simp only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
      rfl
    simp only [sub_re,Complex.re_sum,Complex.add_re,sum_range_succ,sum_range_zero,zero_add,hp.coeff_zero,he₁] at h'
    rw [div_pow,sq_abs] at h'
    ring_nf at h' ⊢
    linarith only [h',hn']
  rw [he,abs_le]
  have ht2 : (f 0).re/t*t = (f 0).re := div_mul_cancel₀ _ ht.ne'
  constructor
  · apply le_of_mul_le_mul_right _ ht
    nlinarith [HH t (by rwa [abs_of_pos ht])]
  · apply le_of_mul_le_mul_right _ ht
    nlinarith [HH (-t) (by rwa [abs_neg,abs_of_pos ht])]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
