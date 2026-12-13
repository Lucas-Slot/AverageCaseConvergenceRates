import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FlatChartJets
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ParabolaTaylorTensor

/-! A coordinate change tangent to the identity through order four
affects the fifth on the physical parabola only at the scale of the
ambient gradient. All other terms are bounded using germs at zero. -/

noncomputable section

open Set Metric Filter Complex
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem coefficient_at_error_order {g : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (hp : HasFPowerSeriesAt g p 0) {A : ℝ} (hA : 0 ≤ A) (m : ℕ)
    (hb : ∀ᶠ z in 𝓝 (0:ℂ), ‖g z‖ ≤ A*‖z‖^m) :
    (∀ k < m, p.coeff k=0) ∧ ‖p.coeff m‖ ≤ A := by
  obtain ⟨R,hR,HR⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hp.analyticAt.eventually_analyticAt.and hb)
  have hd : DifferentiableOn ℂ g (closedBall 0 R) := fun z hz ↦ (HR hz).1.differentiableAt.differentiableWithinAt
  refine ⟨fun k hk ↦ coeff_zero_of_power_error hp hR hA hd m (fun z hz ↦ (HR hz).2) hk,?_⟩
  let ρ : NNReal := ⟨R,hR.le⟩
  have H := (directional_taylor_control hp (R := ρ) (show 0 < ρ from hR) hd
    (fun z hz ↦ ((HR hz).2).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (mem_closedBall_zero_iff.mp hz) m) hA)) (1:ℂ)).1 m
  change ‖p.coeff m‖ ≤ A*R^m*(‖(1:ℂ)‖/R)^m at H
  simpa only [norm_one,one_div,inv_pow,←mul_assoc,mul_assoc A, mul_inv_cancel₀ (pow_ne_zero _ hR.ne'),mul_one] using H

theorem flat_composition_value_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : E → ℂ} {I : E → E} (hf : AnalyticAt ℂ f 0) (hI : ContinuousAt I 0) (hI₀ : I 0=0)
    {C e : ℝ} (hgrad : ‖fderiv ℂ f 0‖ < e) {m : ℕ} (hflat : ∀ᶠ x in 𝓝 0, ‖I x-x‖ ≤ C*‖x‖^m) :
    ∀ᶠ x in 𝓝 0, ‖f (I x)-f x‖ ≤ e*C*‖x‖^m := by
  obtain ⟨r,hr,H⟩ := Metric.nhds_basis_ball.mem_iff.mp (hf.eventually_analyticAt.and
    (hf.fderiv.continuousAt.norm.tendsto.eventually_lt_const hgrad))
  have hi : Tendsto I (𝓝 0) (𝓝 0) := by simpa only [hI₀] using hI.tendsto
  filter_upwards [hflat,ball_mem_nhds (0:E) hr,hi.eventually_mem (ball_mem_nhds (0:E) hr)] with x he hx hx'
  have hlip := (convex_ball (0:E) r).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℂ)
    (fun z hz ↦ (H hz).1.differentiableAt) (fun z hz ↦ (H hz).2.le) hx hx'
  exact hlip.trans ((mul_le_mul_of_nonneg_left he ((norm_nonneg _).trans hgrad.le)).trans_eq (mul_assoc ..).symm)

theorem flat_parabola_fifth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : E → ℂ} {I : E → E} (hf : AnalyticAt ℂ f 0) (hI : ContinuousAt I 0) (hI₀ : I 0=0)
    {C e : ℝ} (hC : 0 ≤ C) (hgrad : ‖fderiv ℂ f 0‖ < e) (hflat : ∀ᶠ x in 𝓝 0, ‖I x-x‖ ≤ C*‖x‖^5)
    (ℓ w : E) {p q : FormalMultilinearSeries ℂ ℂ ℂ}
    (hp : HasFPowerSeriesAt (fun z : ℂ ↦ f (I (z • ℓ+z^2 • w))) p 0)
    (hq : HasFPowerSeriesAt (fun z : ℂ ↦ f (z • ℓ+z^2 • w)) q 0) :
    (∀ k ≤ 4, p.coeff k=q.coeff k) ∧ ‖p.coeff 5-q.coeff 5‖ ≤ e*C*(‖ℓ‖+‖w‖)^5 := by
  let v (z : ℂ) := z • ℓ+z^2 • w
  have he : 0 ≤ e := (norm_nonneg _).trans hgrad.le
  have hv : Tendsto v (𝓝 0) (𝓝 0) := by
    have hc : Continuous v := (continuous_id.smul continuous_const).add ((continuous_id.pow 2).smul continuous_const)
    simpa [v] using (hc.continuousAt (x := 0)).tendsto
  have hb : ∀ᶠ z in 𝓝 (0:ℂ), ‖f (I (v z))-f (v z)‖ ≤ (e*C*(‖ℓ‖+‖w‖)^5)*‖z‖^5 := by
    filter_upwards [hv.eventually (flat_composition_value_bound hf hI hI₀ hgrad hflat),
      ball_mem_nhds (0:ℂ) zero_lt_one] with z hF hz₁
    have h₁ := (mem_ball_zero_iff.mp hz₁).le
    have hvz : ‖v z‖ ≤ (‖ℓ‖+‖w‖)*‖z‖ := by
      apply (norm_add_le ..).trans
      rw [norm_smul,norm_smul,norm_pow]
      have h₂ : ‖z‖^2 ≤ ‖z‖ := by nlinarith only [mul_nonneg (norm_nonneg z) (sub_nonneg.mpr h₁)]
      nlinarith only [mul_le_mul_of_nonneg_right h₂ (norm_nonneg w)]
    calc _ ≤ e*C*‖v z‖^5 := hF
         _ ≤ e*C*((‖ℓ‖+‖w‖)*‖z‖)^5 := mul_le_mul_of_nonneg_left
           (pow_le_pow_left₀ (norm_nonneg _) hvz _) (mul_nonneg he hC)
         _ = _ := by ring
  have H₅ := coefficient_at_error_order (hp.sub hq) (by positivity : 0 ≤ e*C*(‖ℓ‖+‖w‖)^5) 5 hb
  exact ⟨fun k hk ↦ sub_eq_zero.mp (H₅.1 k (by omega)),H₅.2⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
