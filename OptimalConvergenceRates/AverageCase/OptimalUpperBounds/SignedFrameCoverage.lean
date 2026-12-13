import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedChartJacobian

/-! The inverse triangular target map covers the full physical source cap
using a bounded target in the horizontal direction and a J-sized target in
the vertical direction. -/

noncomputable section
open Matrix Complex
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem signedChartFrame_complex_symm {s j : ℝ} (hs : s ≠ 0) (hj : j ≠ 0) (e : ℝ) (z : Fin 2 → ℂ) :
    complexFrame (signedChartFrame hs hj e).symm z =
      ![(z 0-(e:ℂ)*z 1)/((s:ℂ)*(j:ℂ)),z 1/(s:ℂ)] := by
  ext i
  fin_cases i <;> simp [complexFrame_apply,Fin.sum_univ_two,signedChartFrame,Pi.single_apply] <;> ring

theorem signedChartFrame_rectangle {s j : ℝ} (hs : 0 < s) (hj : 0 < j) (e : ℝ) (z : Fin 2 → ℂ) :
    let w := complexFrame (signedChartFrame hs.ne' hj.ne' e).symm z
    ‖w 0‖ ≤ (1+|e|)*‖z‖/(s*j) ∧ ‖w 1‖ ≤ ‖z‖/s := by
  intro w
  have he := signedChartFrame_complex_symm hs.ne' hj.ne' e z
  dsimp only [w]
  rw [he]
  change ‖(z 0-(e:ℂ)*z 1)/((s:ℂ)*(j:ℂ))‖ ≤ _ ∧ ‖z 1/(s:ℂ)‖ ≤ _
  simp only [norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg hs.le,Real.norm_of_nonneg hj.le]
  constructor
  · apply div_le_div_of_nonneg_right _ (mul_nonneg hs.le hj.le)
    have h := norm_sub_le (z 0) ((e:ℂ)*z 1)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs] at h
    apply h.trans
    have H := add_le_add (norm_le_pi_norm z 0) (mul_le_mul_of_nonneg_left (norm_le_pi_norm z 1) (abs_nonneg e))
    linarith
  · exact div_le_div_of_nonneg_right (norm_le_pi_norm z 1) hs.le

theorem signedChartFrame_covers {s j X Y : ℝ} (hs : 0 < s) (hj : 0 < j) (e : ℝ)
    (hX : (1+|e|)*X ≤ Y*(s*j)) (hY : X ≤ Y*s) (z : Fin 2 → ℂ) (hz : ‖z‖ ≤ X) :
    ‖complexFrame (signedChartFrame hs.ne' hj.ne' e).symm z‖ ≤ Y := by
  have h := signedChartFrame_rectangle hs hj e z
  have hYn : 0 ≤ Y := by
    by_contra! hneg
    linarith [mul_neg_of_neg_of_pos hneg hs,norm_nonneg z]
  apply (pi_norm_le_iff_of_nonneg hYn).mpr
  intro i
  fin_cases i
  · exact h.1.trans ((div_le_iff₀ (mul_pos hs hj)).mpr
      ((mul_le_mul_of_nonneg_left hz (by positivity)).trans hX))
  · exact h.2.trans ((div_le_iff₀ hs).mpr (hz.trans hY))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
