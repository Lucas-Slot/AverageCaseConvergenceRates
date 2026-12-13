import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellChord

/-! # Transfer of the measured harmonic cubic to the pre-shear coordinates -/

noncomputable section
open Complex
open scoped ComplexConjugate
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- The area determinant of the real-linear map controls the loss in the
pure cubic coefficient. This bound is uniform in the shear. -/
theorem elliptic_pre_shear_harmonic_window {a b : ℂ} (hab : 1/2 ≤ ‖a‖^2-‖b‖^2) (c : ℂ) :
    ‖c‖ ≤ 4*‖c*a^3+conj (c*b^3)‖ := by
  have hba : ‖b‖ ≤ ‖a‖ := by
    by_contra! h
    nlinarith only [hab,mul_self_lt_mul_self (norm_nonneg a) h]
  have ha : 1/2 ≤ ‖a‖ := by
    by_contra! h
    nlinarith only [hab,mul_self_lt_mul_self (norm_nonneg a) h,sq_nonneg ‖b‖]
  have hgap : 1/4 ≤ ‖a‖^3-‖b‖^3 := by
    nlinarith only [mul_le_mul ha hab (by positivity : 0 ≤ (1:ℝ)/2) (norm_nonneg a),
      mul_nonneg (sub_nonneg.mpr hba) (sq_nonneg ‖b‖)]
  have H := norm_sub_norm_le (c*a^3) (-conj (c*b^3))
  simp only [norm_neg,norm_mul,norm_pow,Complex.norm_conj,sub_neg_eq_add] at H
  nlinarith only [H,mul_le_mul_of_nonneg_left hgap (norm_nonneg c)]


/-- Under the real-linear map `z ↦ a*z+b*conj z`, the cubic splits into
one pure cubic and one trace cubic. -/
theorem elliptic_harmonic_cubic_pullback (a b c z : ℂ) :
    (c*(a*z+b*conj z)^3).re =
      ((c*a^3+conj (c*b^3))*z^3).re+
        (3*(c*a^2*b+conj (c*a*b^2))*z).re*Complex.normSq z := by
  simp [Complex.mul_re,Complex.mul_im,Complex.normSq_apply,pow_succ]
  <;> ring

/-- The coefficients of the near-identity normalizing real-linear map. -/
theorem elliptic_shear_complex_form (d s : ℝ) :
    let a : ℂ := ((d+1)/2 : ℝ) - (s/2 : ℝ)*I
    let b : ℂ := ((d-1)/2 : ℝ) + (s/2 : ℝ)*I
    ‖a‖^2-‖b‖^2 = d ∧ ∀ z : ℂ, a*z+b*conj z = ((d*z.re+s*z.im : ℝ) : ℂ)+z.im*I := by
  intro a b
  constructor
  · rw [←Complex.normSq_eq_norm_sq,←Complex.normSq_eq_norm_sq]
    simp [a,b,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
    ring
  · intro z
    apply Complex.ext <;> simp [a,b,Complex.mul_re,Complex.mul_im] <;> ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
