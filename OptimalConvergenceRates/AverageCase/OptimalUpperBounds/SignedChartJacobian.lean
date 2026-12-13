import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalBlockJacobian

/-! The Jacobian of the signed quartic chart in the original Gaussian units.
The parent radius cancels. Summing the bounded shear bins uses one power of J. -/

noncomputable section
open Matrix Finset Complex
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def signedChartFrame {s J : ℝ} (hs : s ≠ 0) (hJ : J ≠ 0) (x : ℝ) : ChartFrame 2 where
  toFun z := ![s*(J*z 0+x*z 1),s*z 1]
  invFun z := ![(z 0-x*z 1)/(s*J),z 1/s]
  left_inv z := by ext i; fin_cases i <;> simp <;> field_simp <;> ring
  right_inv z := by ext i; fin_cases i <;> simp <;> field_simp <;> ring
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' t v := by ext i; fin_cases i <;> simp <;> ring

theorem signedChartFrame_det_symm {s J : ℝ} (hs : s ≠ 0) (hJ : J ≠ 0) (x : ℝ) :
    LinearMap.det (signedChartFrame hs hJ x).symm.toLinearMap = 1/(s^2*J) := by
  rw [←LinearMap.det_toMatrix',Matrix.det_fin_two]
  simp [LinearMap.toMatrix'_apply,signedChartFrame,Pi.single_apply]
  <;> ring

theorem signedChartFrame_complex {s J : ℝ} (hs : s ≠ 0) (hJ : J ≠ 0) (x : ℝ) (z : Fin 2 → ℂ) :
    complexFrame (signedChartFrame hs hJ x) z = ![(s : ℂ)*((J : ℂ)*z 0+(x : ℂ)*z 1),(s : ℂ)*z 1] := by
  ext1 i
  fin_cases i <;> simp [complexFrame_apply,Fin.sum_univ_two,signedChartFrame,Pi.single_apply] <;> ring

theorem signedChartFrame_norm {s J : ℝ} (hs : 0 < s) (hJ : 0 < J) (x : ℝ) (z : Fin 2 → ℂ) :
    ‖complexFrame (signedChartFrame hs.ne' hJ.ne' x) z‖ ≤ s*(1+J+|x|)*‖z‖ := by
  rw [signedChartFrame_complex]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have hh (j : Fin 2) := norm_le_pi_norm z j
  fin_cases i
  · change ‖(s : ℂ)*((J : ℂ)*z 0+(x : ℂ)*z 1)‖ ≤ _
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hs.le]
    have H := norm_add_le ((J : ℂ)*z 0) ((x : ℂ)*z 1)
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hJ.le,Real.norm_eq_abs] at H
    exact (mul_le_mul_of_nonneg_left (H.trans
      (add_le_add (mul_le_mul_of_nonneg_left (hh 0) hJ.le) (mul_le_mul_of_nonneg_left (hh 1) (abs_nonneg x)))) hs.le).trans
        (show s*(J*‖z‖+|x| * ‖z‖) ≤ s*(1+J+|x|)*‖z‖ by nlinarith only [mul_nonneg hs.le (norm_nonneg z)])
  · change ‖(s : ℂ)*z 1‖ ≤ _
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hs.le]
    exact (mul_le_mul_of_nonneg_left (hh 1) hs.le).trans
      (mul_le_mul_of_nonneg_right (show s ≤ s*(1+J+|x|) by nlinarith [mul_nonneg hs.le (abs_nonneg x),mul_nonneg hs.le hJ.le]) (norm_nonneg z))

theorem signed_chart_physical_det {a r J A δ : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hJ : 0 < J) (hA : 0 < A) (hδ : 0 < δ) (x : ℝ) :
    let T := signedChartFrame (show r/(a*J) ≠ 0 by positivity) hJ.ne' x
    |(physicalBlockMatrix T (2/(δ^2*A*r^4)) (δ*a)).det| =
      (2^12*δ^14)⁻¹*r^10*A^12*J^19 := by
  intro T
  have hd : (physicalBlockMatrix T (2/(δ^2*A*r^4)) (δ*a)).det =
      (2^12*δ^14)⁻¹*r^10*A^12*J^19 := by
    rw [physicalBlockMatrix_det,signedChartFrame_det_symm]
    field_simp
    <;> ring
  rw [hd,abs_of_nonneg (by positivity)]

theorem signed_chart_shear_sum {a r J A δ C : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hJ : 0 < J) (hA : 0 < A) (hδ : 0 < δ) {N : ℕ} (hN : (N : ℝ)*J ≤ C) (x : Fin N → ℝ) :
    (∑ i, |(physicalBlockMatrix (signedChartFrame (show r/(a*J) ≠ 0 by positivity) hJ.ne' (x i))
      (2/(δ^2*A*r^4)) (δ*a)).det|) ≤ C*((2^12*δ^14)⁻¹*r^10*A^12*J^18) := by
  simp_rw [signed_chart_physical_det ha hr hJ hA hδ]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have H := mul_le_mul_of_nonneg_right hN (show 0 ≤ (2^12*δ^14)⁻¹*r^10*A^12*J^18 by positivity)
  convert H using 1 <;> ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
