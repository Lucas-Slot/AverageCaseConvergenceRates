import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ElementaryShift
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealQuarticAxisPersistence

/-! On a stopped analytic disk the leading quartic is bounded below on real
directions, with an error linear in the stopping radius. -/

noncomputable section

open Set Metric Complex Finset Filter MvPolynomial
open scoped Topology ComplexOrder
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem signed_fourth_unit_disk {f : (Fin 2 → ℂ) → ℂ}
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt f p 0)
    {M F r : ℝ} (hM : 0 ≤ M) (hF : 0 ≤ F) (hr : 0 < r) (hr' : r ≤ 1/4)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) (hb : ∀ z ∈ closedBall 0 1, ‖f z‖ ≤ M^2)
    (hn : ∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1 → 0 ≤ f (realSlice x))
    (hval : ∀ x : Fin 2 → ℝ, ‖x‖ ≤ r → (f (realSlice x)).re ≤ F^2*r^4)
    (v : Fin 2 → ℝ) :
    -(81*(2*M^2+2*(16*M)*(2*F+16*M))*r) * ‖v‖^4 ≤ directionalCoeff p (realSlice v) 4 := by
  let K := 81*(2*M^2+2*(16*M)*(2*F+16*M))
  let C (k : ℕ) := directionalCoeff p (realSlice v) k
  let Q := realTaylor p 4
  have he := real_quartic_approximation hp hf hb hr.le (by linarith : r ≤ 1/2)
  have low (x : Fin 2 → ℝ) : -(K*r*(r^4+‖x‖^4)) ≤ eval x Q :=
    planar_quartic_lower hM hF (by positivity : 0 ≤ 2*M^2) hr hr' Q (realTaylor_degree ..)
      hf hb hn hval he x
  have eval' (t : ℝ) : eval (t • v) Q = ∑ k ∈ range 5, t^k * C k := by
    rw [eval_realTaylor, Complex.re_sum]
    apply sum_congr rfl
    intro k _
    have H := directionalCoeff_smul p (realSlice v) k t
    change directionalCoeff p (realSlice (t • v)) k = t^k * C k
    have hslice : realSlice (t • v) = (t : ℂ) • realSlice v := by ext i; simp [realSlice, smul_eq_mul]
    rw [hslice, H, mul_comm]
  let g (s : ℝ) := C 0*s^4 + C 1*s^3 + C 2*s^2 + C 3*s + C 4 +
    K*r*(r^4*s^4+‖v‖^4)

  have hg (s : ℝ) (hs : 0 < s) : 0 ≤ g s := by
    have H := low (s⁻¹ • v)
    rw [eval', norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)] at H
    simp [sum_range_succ] at H
    have H' := mul_le_mul_of_nonneg_right H (pow_nonneg hs.le 4)
    field_simp [hs.ne'] at H'
    dsimp [g]
    linarith only [H']
  have hz : 0 ≤ g 0 := by
    have hcont : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (g 0)) :=
      (show Continuous g by dsimp [g]; fun_prop).continuousWithinAt
    exact ge_of_tendsto hcont (by filter_upwards [self_mem_nhdsWithin] with s hs using hg s hs)
  norm_num [g] at hz
  change -(K*r)*‖v‖^4 ≤ C 4
  linarith only [hz]
end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
