import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalScaledMonicCoefficients

/-! Lower coefficients of a monic quartic at a grid point near its root cluster. -/

noncomputable section

open Set Metric Polynomial
open scoped ComplexConjugate

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalSquareExtension

private theorem scale_coefficient (a : Fin 4 → ℂ) (c : ℝ) {j σ : ℝ}
    (hj : 0 < j) (hσ : 0 < σ) (i : Fin 4) :
    scaledCoefficients c σ a i =
      ((j : ℂ)/(σ : ℂ))^(4-i.val) * scaledCoefficients c j a i := by
  have hj' : (j : ℂ) ≠ 0 := by exact_mod_cast hj.ne'
  have hσ' : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
  fin_cases i <;> simp [scaledCoefficients] <;> field_simp <;> ring

private theorem low_quartic_coefficient (a : Fin 4 → ℂ) (i : Fin 4) :
    (quartic a).coeff i.val = a i := by
  fin_cases i <;> simp [quartic, cubic, coeff_X_pow, coeff_C, coeff_X]

/-- At scale `σ ≥ j` the rescaled lower coefficients are bounded by `16*j/σ`
if all four roots lie within `j` of the chosen real center. -/
theorem centered_root_coefficient_bound {f : (Fin 2 → ℂ) → ℂ} {S a₄ : ℝ} {d : DiskCompression}
    (P : HorizontalCurvatureQuartic f S d a₄) {c j σ : ℝ} (hj : 0 < j) (hjσ : j ≤ σ)
    (hroot : P.rootRadius + |P.first.re-c| ≤ j) :
    ‖scaledCoefficients c σ (P.coeff 0)‖ ≤ 16*(j/σ) := by
  have hσ := hj.trans_le hjσ
  have hclose (r : ℂ) (hr : ‖r-(P.first.re : ℂ)‖ ≤ P.rootRadius) : ‖r-(c : ℂ)‖ ≤ j := by
    calc _ ≤ ‖r-(P.first.re : ℂ)‖ + ‖(P.first.re : ℂ)-(c : ℂ)‖ := norm_sub_le_norm_sub_add_norm_sub ..
         _ ≤ P.rootRadius + |P.first.re-c| := add_le_add hr (by simp [← Complex.ofReal_sub,Real.norm_eq_abs])
         _ ≤ j := hroot
  have h₁ := hclose P.first (le_max_left ..)
  have h₂ := hclose P.second (le_max_right ..)
  have hc (r : ℂ) : ‖conj r-(c : ℂ)‖ = ‖r-(c : ℂ)‖ := by
    simpa only [map_sub,Complex.conj_ofReal] using Complex.norm_conj (r-(c : ℂ))
  let p := scaledCoefficients c j (P.coeff 0)
  have hcircle (z : ℂ) (hz : ‖z‖ = 1) : ‖(quartic p).eval z‖ ≤ 16 := by
    have H (r : ℂ) (hr : ‖r-(c : ℂ)‖ ≤ j) : ‖(c : ℂ)+(j : ℂ)*z-r‖ ≤ 2*j := by
      rw [show (c : ℂ)+(j : ℂ)*z-r = (j : ℂ)*z-(r-(c : ℂ)) by ring]
      exact (norm_sub_le ..).trans (by rw [norm_mul,hz,mul_one,Complex.norm_real,Real.norm_of_nonneg hj.le]; linarith)
    have hprod := mul_le_mul (mul_le_mul (mul_le_mul (H _ h₁) (H _ ((hc _).trans_le h₁))
        (norm_nonneg _) (by positivity)) (H _ h₂) (norm_nonneg _) (by positivity))
      (H _ ((hc _).trans_le h₂)) (norm_nonneg _) (by positivity)
    rw [scaledCoefficients_eval c hj, P.axis, norm_mul, norm_inv, norm_pow,
      Complex.norm_real,Real.norm_of_nonneg hj.le]
    simp only [norm_mul]
    exact (mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ (j^4)⁻¹)).trans_eq (by field_simp; ring)
  have hratio : 0 ≤ j/σ := div_nonneg hj.le hσ.le
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have H := circle_coefficient_bound (quartic p) (by norm_num : (0 : ℝ) ≤ 16) hcircle i.val
  rw [low_quartic_coefficient] at H
  rw [scale_coefficient _ c hj hσ i, norm_mul, norm_pow, norm_div, Complex.norm_real,
    Complex.norm_real,Real.norm_of_nonneg hj.le,Real.norm_of_nonneg hσ.le]
  have hpow : (j/σ)^(4-i.val) ≤ j/σ := by
    simpa using pow_le_pow_of_le_one hratio ((div_le_one hσ).mpr hjσ) (show 1 ≤ 4-i.val by omega)
  exact (mul_le_mul hpow H (norm_nonneg _) hratio).trans_eq (mul_comm ..)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalSquareExtension
