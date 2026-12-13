import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealDiskTaylorJets
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.LocalSquareFactors

/-! A nonnegative analytic objective bounded at the target scale remains
of fourth-order size on every fixed multiple of its target disk. -/

noncomputable section
open Set Metric Complex
open scoped ComplexOrder
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem real_disk_growth {n : ℕ} {f : (Fin n → ℂ) → ℂ} {M A r B : ℝ}
    (hM : 0 ≤ M) (hA : 0 ≤ A) (hr : 0 < r) (hr' : r ≤ 1/2) (hB : 0 < B) (hBr : B*r ≤ 1/2)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) (hb : ∀ z ∈ closedBall 0 1, ‖f z‖ ≤ M)
    (hn : ∀ x : Fin n → ℝ, ‖x‖ ≤ 1 → 0 ≤ f (realSlice x))
    (hsmall : ∀ x : Fin n → ℝ, ‖x‖ ≤ r → (f (realSlice x)).re ≤ A*r^4)
    (x : Fin n → ℝ) (hx : ‖x‖ ≤ B*r) :
    (f (realSlice x)).re ≤ (2*A+16*(A+2*M)*B^2+4*M*B^4)*r^4 := by
  obtain ⟨p,hp⟩ := hf 0 (mem_closedBall_self zero_le_one)
  have hd : DifferentiableOn ℂ f (closedBall 0 1) := fun z hz ↦ (hf z hz).differentiableAt.differentiableWithinAt
  have he (s : ℝ) (v : Fin n → ℝ) : realSlice (s • v)=(s:ℂ) • realSlice v := by
    funext j
    simp [realSlice,smul_eq_mul]
  let w := (B*r)⁻¹ • x
  have hBr' := mul_pos hB hr
  have hw : ‖w‖ ≤ 1 := by
    dsimp [w]; rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hBr'.le),← div_eq_inv_mul, div_le_one hBr']
    exact hx
  have hxw : x=(B*r) • w := by
    rw [show (B*r) • w = ((B*r)*(B*r)⁻¹) • x from (smul_smul ..),mul_inv_cancel₀ hBr'.ne',one_smul]
  have hcoef := real_disk_taylor_jets hp (R := 1) (by norm_num) hd hb hr hr'
    ((norm_realSlice_le w).trans hw) (A := A) (fun u hu ↦ by
      rw [← he]
      have hnorm : ‖(u*r) • w‖ ≤ r := by
        rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos hr]
        exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) hr.le) hw).trans (mul_le_of_le_one_left hr.le hu)
      have hnn := (Complex.nonneg_iff.mp (hn _ (hnorm.trans (hr'.trans (by norm_num))))).1
      rw [abs_of_nonneg hnn]
      exact hsmall _ hnorm) (2 : Fin 4)
  have h₂ : |directionalCoeff p (realSlice w) 2| ≤ 8*(A+2*M)*r^2 := by simpa using hcoef
  have hzero : (f 0).re ≤ A*r^4 := by
    have hh := hsmall 0 (by simpa using hr.le)
    rwa [show realSlice (0 : Fin n → ℝ)=0 by ext i; simp [realSlice]] at hh
  have hre : realSlice (-x) = -realSlice x := by ext i; simp [realSlice]
  have hneg := (Complex.nonneg_iff.mp (hn (-x) (by rw [norm_neg]; linarith only [hx,hBr]))).1
  rw [hre] at hneg
  have H := positive_symmetric_value hp (R := 1) (by norm_num) hd hb
    ((norm_realSlice_le x).trans (hx.trans hBr)) hneg
  have hquad : directionalCoeff p (realSlice x) 2=directionalCoeff p (realSlice w) 2*(B*r)^2 := by
    conv_lhs => rw [hxw,he,directionalCoeff_smul]
  rw [hquad,norm_realSlice_eq] at H
  norm_num only [NNReal.coe_one,div_one] at H
  have h₂' := mul_le_mul_of_nonneg_right ((le_abs_self _).trans h₂) (sq_nonneg (B*r))
  have h₄ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 4) (by positivity : 0 ≤ 4*M)
  nlinarith only [H,hzero,h₂',h₄]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
