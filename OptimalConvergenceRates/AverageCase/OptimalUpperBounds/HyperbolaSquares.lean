import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HyperbolaDivision
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.LocalSquareFactors
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerCoordinateImage

/-! The last square in the smooth-hyperbola construction. Matching the value
and normal derivative on the conic leaves a bounded positive unit after two
divisions. The norm and the factor count are independent of its neck size. -/

noncomputable section
open Set Metric Complex Matrix
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem hyperbola_square_factors (E A B : BidiskWiener) {a : ℝ} (ha₀ : a ≠ 0)
    (ha : |a| ≤ 1/2) (hE : ‖E‖ ≤ 1/8)
    (hvan : ∀ x : ℂ, |a| < ‖x‖ → ‖x‖ < 1 → wienerEval E (x,-(a:ℂ)/x) = 0)
    (hder : ∀ x : ℂ, |a| < ‖x‖ → ‖x‖ < 1 → deriv (fun y ↦ wienerEval E (x,y)) (-(a:ℂ)/x) = 0) :
    let F (z : Fin 2 → ℂ) := wienerEval A (z 0,z 1)^2 + wienerEval B (z 0,z 1)^2 +
      ((z 0*z 1+(a:ℂ))^2 + wienerEval E (z 0,z 1))
    LocalSquareFactors F (1/2) 0 (max 4 (max (‖A‖^2) (‖B‖^2))) 3 := by
  intro F
  obtain ⟨q, hq, hv⟩ := hyperbola_double_division E ha₀ ha hvan hder
  let pair (z : Fin 2 → ℂ) := (z 0,z 1)
  have hpair (z : Fin 2 → ℂ) : ‖pair z‖ ≤ ‖z‖ := max_le (norm_le_pi_norm z 0) (norm_le_pi_norm z 1)
  have hpa (z : Fin 2 → ℂ) : AnalyticAt ℂ pair z :=
    (((ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).prod
      (ContinuousLinearMap.proj (1 : Fin 2))).analyticAt z)
  let D := closedBall (0 : Fin 2 → ℂ) (1/2)
  have hz' {z : Fin 2 → ℂ} (hz : z ∈ D) : pair z ∈ ball 0 1 :=
    mem_ball_zero_iff.mpr ((hpair z).trans_lt ((mem_closedBall_zero_iff.mp hz).trans_lt (by norm_num)))
  have heval (b : BidiskWiener) (z : Fin 2 → ℂ) (hz : z ∈ D) :
      AnalyticAt ℂ (fun w ↦ wienerEval b (pair w)) z := (wienerEval_analytic b _ (hz' hz)).comp (hpa z)
  have hnorm (b : BidiskWiener) (z : Fin 2 → ℂ) (hz : z ∈ D) : ‖wienerEval b (pair z)‖ ≤ ‖b‖ :=
    wienerEval_norm b (mem_ball_zero_iff.mp (hz' hz)).le
  have hre (b : BidiskWiener) (x : Fin 2 → ℝ) : (wienerEval b (pair (realSlice x))).im = 0 := by
    obtain ⟨v,hv⟩ := wienerEval_real b (x 0) (x 1)
    change (wienerEval b ((x 0 : ℂ),(x 1 : ℂ))).im = 0
    rw [hv, Complex.ofReal_im]
  let unit (z : Fin 2 → ℂ) := 1+wienerEval q (pair z)
  have hq₁ : ‖q‖ ≤ 1/2 := by linarith
  obtain ⟨u, hu, hs, hn, hr⟩ := analytic_sqrt_unit (f := unit) (U := D)
    (fun z hz ↦ analyticAt_const.add (heval q z hz)) (fun z hz ↦ by
      have hh := (abs_le.mp ((abs_re_le_norm _).trans ((hnorm q z hz).trans hq₁))).1
      change 0 < (1:ℂ).re+(wienerEval q (pair z)).re
      norm_num
      linarith)
  let g (z : Fin 2 → ℂ) := z 0*z 1+(a:ℂ)
  have hga (z : Fin 2 → ℂ) : AnalyticAt ℂ g z :=
    (((ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z).mul
      ((ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z)).add analyticAt_const
  have hg (z : Fin 2 → ℂ) (hz : z ∈ D) : ‖g z‖ ≤ 1 := by
    apply (norm_add_le ..).trans
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h₀ := (norm_le_pi_norm z 0).trans (mem_closedBall_zero_iff.mp hz)
    have h₁ := (norm_le_pi_norm z 1).trans (mem_closedBall_zero_iff.mp hz)
    have hprod := mul_le_mul h₀ h₁ (norm_nonneg _) (by norm_num)
    linarith only [hprod, ha]
  let factors : Fin 3 → (Fin 2 → ℂ) → ℂ := ![fun z ↦ wienerEval A (pair z),
    fun z ↦ wienerEval B (pair z), fun z ↦ g z * u z]
  refine ⟨factors, ?_, ?_⟩
  · intro i z hz
    have hzD : z ∈ D := mem_closedBall_zero_iff.mpr hz
    fin_cases i
    · exact ⟨heval A z hzD, (pow_le_pow_left₀ (norm_nonneg _) (hnorm A z hzD) 2).trans
        ((le_max_left ..).trans (le_max_right ..))⟩
    · exact ⟨heval B z hzD, (pow_le_pow_left₀ (norm_nonneg _) (hnorm B z hzD) 2).trans
        ((le_max_right ..).trans (le_max_right ..))⟩
    · refine ⟨(hga z).mul (hu z hzD), ?_⟩
      change ‖g z * u z‖^2 ≤ _
      rw [norm_mul, mul_pow, hn z hzD]
      apply (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hg z hzD))).trans
      apply le_trans _ (le_max_left ..)
      have hh := norm_add_le (1 : ℂ) (wienerEval q (pair z))
      rw [norm_one] at hh
      change ‖1+wienerEval q (pair z)‖ ≤ 4
      linarith only [hh, (hnorm q z hzD).trans hq₁]
  · intro x hx
    let z := realSlice x
    have hz : z ∈ D := mem_closedBall_zero_iff.mpr ((norm_realSlice_le x).trans hx)
    have hcoord (i : Fin 2) : ‖z i‖ < 1 :=
      ((norm_le_pi_norm z i).trans (mem_closedBall_zero_iff.mp hz)).trans_lt (by norm_num)
    constructor
    · intro i
      fin_cases i
      · exact hre A x
      · exact hre B x
      · have him := hr z hz (by simp [unit, z, hre])
        change (g z * u z).im = 0
        simp [Complex.mul_im, him, g, z, realSlice]
    · change F z + (0:ℂ) = ∑ i, factors i z^2
      simp only [Fin.sum_univ_three, factors, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, add_zero]
      change _ = wienerEval A (pair z)^2+wienerEval B (pair z)^2+(g z*u z)^2
      rw [mul_pow, hs z hz]
      dsimp only [F, g, unit, pair]
      rw [hv _ _ (hcoord 0) (hcoord 1)]
      ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
