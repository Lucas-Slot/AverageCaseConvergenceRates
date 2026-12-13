import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticCentralRadialModes

/-! The sharper central estimate for the actual stationary branch. The
first error is the fifth tail, the remaining errors are the displacement
of the true harmonics and the displaced radial square, as in (A2). -/

noncomputable section

open Set Metric Complex
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_stationary_trace_error {R m η : ℝ} (hR : 0 < R) (hm : 0 ≤ m) (hη : 0 ≤ η)
    {h : Fin 4 → ℂ} (hh : ‖ellipticScaledModes R h‖ ≤ m) {P : ℂ × ℂ → ℂ}
    (hP : AnalyticOnNhd ℂ P (closedBall 0 (8*R)))
    (herr : ∀ w : ℂ × ℂ, ‖w‖ ≤ 8*R → ‖P w-ellipticConicModes h w‖ ≤ η)
    {z g : ℂ} (hz : z ∈ closedAnnulus (1/4) 4) (hg : ‖g‖ ≤ 1/2) (c₀ : ℝ)
    (hstat : ellipticRadialDenominator (R^2) g*g+ellipticFiberDerivative (ellipticRadialEval P) (ellipticConicPoint R z,g) = 0) :
    let x := ellipticConicPoint R z
    R^4*‖g‖ ≤ η+32768*m ∧
    ‖ellipticPhysicalProfile (R^2) c₀ P ((1+g) • x) - ((c₀ : ℂ)+ellipticConicModes h x)‖ ≤
      η+30720*m*‖g‖+9*R^4*‖g‖^2 := by
  intro x
  have hz₀ : 0 < ‖z‖ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/4) hz.1
  have hi : ‖z⁻¹‖ ≤ 4 := by simpa [norm_inv] using (inv_le_inv₀ hz₀ (by norm_num : (0 : ℝ) < 1/4)).mpr hz.1
  have hx : ‖x‖ ≤ 4*R := (ellipticConicPoint_norm hR.le hz.2 hi).trans_eq (mul_comm ..)
  have he (t : ℂ) (ht : ‖t‖ ≤ 1) : AnalyticAt ℂ (ellipticRadialEval P) (x,t) ∧ ‖ellipticRadialEval P (x,t)‖ ≤ η+32768*m := by
    refine ⟨ellipticRadialEval_analytic (hP _ (mem_closedBall_zero_iff.mpr ?_)),
      (elliptic_central_radial_mode_bounds hR hh herr hz ht).1⟩
    rw [norm_smul]
    have hscale : ‖1+t‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    exact (mul_le_mul hscale hx (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  have HD := elliptic_fiber_derivative_bound hg he
  have hnorm := congrArg norm (eq_neg_of_add_eq_zero_left hstat)
  rw [norm_mul,norm_neg] at hnorm
  have hlow := mul_le_mul_of_nonneg_right (ellipticRadialDenominator_lower (sq_pos_of_pos hR) hg) (norm_nonneg g)
  have hdisp : R^4*‖g‖ ≤ η+32768*m := by
    change ‖ellipticFiberDerivative (ellipticRadialEval P) (x,g)‖ ≤ _ at HD
    change _ = ‖ellipticFiberDerivative (ellipticRadialEval P) (x,g)‖ at hnorm
    nlinarith only [HD,hnorm,hlow,hη,hm]
  have hPchange := (elliptic_central_radial_mode_bounds hR hh herr hz (hg.trans (by norm_num))).2
  have h₂ : ‖2+g‖ ≤ 3 := (norm_add_le _ _).trans (by norm_num; linarith)
  have hrad : ‖(((R^2 : ℝ) : ℂ))^2*((1+g)^2-1)^2‖ ≤ 9*R^4*‖g‖^2 := by
    rw [show (1+g)^2-1=g*(2+g) by ring,norm_mul,norm_pow,norm_pow,norm_mul,
      Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),mul_pow]
    have H := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₂ 2) (mul_nonneg (sq_nonneg (R^2)) (sq_nonneg ‖g‖))
    linarith only [H]
  have hxy := ellipticConicPoint_product R (norm_pos_iff.mp hz₀)
  rw [ellipticPhysicalProfile_on_conic hxy c₀ P]
  rw [show (((R^2:ℝ):ℂ))^2*((1+g)^2-1)^2+ellipticRadialEval P (x,g)+c₀-(c₀+ellipticConicModes h x) =
      (((R^2:ℝ):ℂ))^2*((1+g)^2-1)^2+(ellipticRadialEval P (x,g)-ellipticConicModes h x) by ring]
  exact ⟨hdisp,(norm_add_le ..).trans ((add_le_add hrad hPchange).trans_eq (add_comm ..))⟩

/-- An arbitrarily small relative A2 error follows if the fifth tail is
small relative to the measured harmonics and their amplitude is small
relative to the radial scale to the fourth power. -/
theorem elliptic_stationary_trace_tolerance {ε : ℝ} (hε : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {R m η : ℝ}, 0 < R → 0 < m → 0 ≤ η → η ≤ κ*m → m ≤ κ*R^4 →
      ∀ {h : Fin 4 → ℂ}, ‖ellipticScaledModes R h‖ ≤ m → ∀ {P : ℂ × ℂ → ℂ},
      AnalyticOnNhd ℂ P (closedBall 0 (8*R)) →
      (∀ w : ℂ × ℂ, ‖w‖ ≤ 8*R → ‖P w-ellipticConicModes h w‖ ≤ η) →
      ∀ {z g : ℂ}, z ∈ closedAnnulus (1/4) 4 → ‖g‖ ≤ 1/2 → ∀ c₀ : ℝ,
      ellipticRadialDenominator (R^2) g*g+ellipticFiberDerivative (ellipticRadialEval P) (ellipticConicPoint R z,g) = 0 →
      ‖ellipticPhysicalProfile (R^2) c₀ P ((1+g) • ellipticConicPoint R z) -
        ((c₀ : ℂ)+ellipticConicModes h (ellipticConicPoint R z))‖ ≤ m*ε := by
  let κ := min 1 (ε/12000000000)
  have hκ : 0 < κ := lt_min zero_lt_one (by positivity)
  have hκ₁ : κ ≤ 1 := min_le_left ..
  have hκε : κ ≤ ε/12000000000 := min_le_right ..
  refine ⟨κ,hκ,?_⟩
  intro R m η hR hm hη htail hsmall h hh P hP herr z g hz hg c₀ hstat
  obtain ⟨hd,he⟩ := elliptic_stationary_trace_error hR hm.le hη hh hP herr hz hg c₀ hstat
  have hηm : η ≤ m := htail.trans (mul_le_of_le_one_left hm.le hκ₁)
  have hd' : R^4*‖g‖ ≤ 32769*m := by linarith only [hd,hηm]
  have hgκ : ‖g‖ ≤ 32769*κ := by
    apply (le_of_mul_le_mul_left (a := R^4) _ (by positivity))
    nlinarith only [hd',hsmall]
  apply he.trans
  have hsquare := mul_le_mul_of_nonneg_right hd' (norm_nonneg g)
  have hgκ' := mul_le_mul_of_nonneg_left hgκ hm.le
  have hεm := mul_le_mul_of_nonneg_right hκε hm.le
  nlinarith only [htail,hsquare,hgκ',hεm,mul_nonneg hκ.le hm.le]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
