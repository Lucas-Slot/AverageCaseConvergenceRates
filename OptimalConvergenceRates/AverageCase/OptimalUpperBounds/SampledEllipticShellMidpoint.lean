import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellQuartic
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticAngularPolynomial

/-! # The angular slot of the true normalized root pair -/

noncomputable section
open Complex Polynomial Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- In coordinates in which the midpoint of the two upper roots is `I`, the two real
parameters are the components of their squared complex half-gap. -/
def midpointQuarticRow (α β : ℝ) : ℝ[X] :=
  roundQuarticRow + (monomial 2 (-α / 2) + monomial 1 β + monomial 0 (α / 2 + (α ^ 2 + β ^ 2) / 4))

theorem midpoint_quartic_factor (α β : ℝ) :
    (midpointQuarticRow α β).map ofRealHom =
      C (1/4 : ℂ) * (((X - C I)^2 - C ((α : ℂ) + β*I)) *
        ((X + C I)^2 - C ((α : ℂ) - β*I))) := by
  apply Polynomial.funext
  intro z
  simp only [midpointQuarticRow, roundQuarticRow, Polynomial.map_add, Polynomial.map_monomial,
    Polynomial.eval_add, Polynomial.eval_monomial, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, Complex.ofRealHom_eq_coe]
  push_cast
  ring_nf
  norm_num [pow_succ, Complex.I_mul_I] <;> ring

private theorem midpoint_rotation (α β : ℝ) :
    ellipticAngularDerivative 4 (midpointQuarticRow α β) =
      monomial 3 (2*α) + monomial 2 (-6*β) +
        monomial 1 (-6*α - 2*(α^2 + β^2)) + monomial 0 (2*β) := by
  apply Polynomial.funext
  intro z
  norm_num [ellipticAngularDerivative, midpointQuarticRow, roundQuarticRow, derivative_monomial,
    Polynomial.eval_monomial] <;> ring

private theorem midpoint_value (α β : ℝ) :
    circleEval (midpointQuarticRow α β) =
      ((α + (α^2 + β^2)/4 : ℝ) : ℂ) + (β : ℂ) * I := by
  have hm (n : ℕ) (c : ℝ) : circleEval (monomial n c) = (c : ℂ) * I ^ n := by
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, circleEval_C, circleEval_X]
  simp only [midpointQuarticRow, roundQuarticRow, map_add, hm]
  norm_num [Complex.I_sq, pow_succ] <;> ring

theorem midpoint_gap_le_angular {α β : ℝ} (hgap : |α|+|β| ≤ 1) :
    |α|+|β| ≤ ‖circleEval (ellipticAngularDerivative 4 (midpointQuarticRow α β))‖ := by
  let s := |α|+|β|
  have h₀ : 0 ≤ s := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hsq : α^2 + β^2 ≤ s := by
    have H := mul_le_of_le_one_right h₀ hgap
    dsimp only [s] at *
    nlinarith only [H, sq_abs α, sq_abs β, mul_nonneg (abs_nonneg α) (abs_nonneg β)]
  rw [circleEval_angular, norm_mul, norm_mul, norm_mul]
  norm_num
  change s ≤ 8 * ‖circleEval (midpointQuarticRow α β)‖
  rw [midpoint_value]
  let z : ℂ := ((α + (α^2 + β^2)/4 : ℝ) : ℂ) + (β : ℂ) * I
  have hr : |α + (α^2 + β^2)/4| ≤ ‖z‖ := by
    simpa only [z, Complex.add_re, Complex.mul_I_re, Complex.ofReal_re, Complex.ofReal_im, neg_zero, add_zero] using abs_re_le_norm z
  have hi : |β| ≤ ‖z‖ := by
    simpa only [z, Complex.add_im, Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im, zero_add] using abs_im_le_norm z
  have hu := abs_le.mp hr
  have haa : |α| ≤ ‖z‖ + (α^2 + β^2)/4 := abs_le.mpr ⟨by linarith only [hu.1], by
    nlinarith only [hu.2, sq_nonneg α, sq_nonneg β]⟩
  change s ≤ 8 * ‖z‖
  dsimp only [s] at *
  linarith only [haa, hi, hsq, norm_nonneg z]

/-- The gap controls every quartic coefficient, and evaluating its angular derivative at
the repeated complex direction detects it uniformly, including at a double pair. -/
theorem midpoint_quartic_control {α β : ℝ} (hgap : |α| + |β| ≤ 1) :
    let s := |α| + |β|
    let q := midpointQuarticRow α β
    (∀ i, ‖(q - roundQuarticRow).coeff i‖ ≤ s) ∧
      (∀ i, |(ellipticAngularDerivative 4 q).coeff i| ≤ 8 * ‖circleEval (ellipticAngularDerivative 4 q)‖) := by
  intro s q
  have h₀ : 0 ≤ s := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hsq : α^2 + β^2 ≤ s := by
    have H := mul_le_of_le_one_right h₀ hgap
    dsimp only [s] at *
    nlinarith only [H, sq_abs α, sq_abs β, mul_nonneg (abs_nonneg α) (abs_nonneg β)]
  have ha := abs_le.mp (le_rfl : |α| ≤ |α|)
  have hb := abs_le.mp (le_rfl : |β| ≤ |β|)
  have hsize : s ≤ ‖circleEval (ellipticAngularDerivative 4 q)‖ := midpoint_gap_le_angular hgap
  constructor
  · intro i
    change ‖((roundQuarticRow + _) - roundQuarticRow).coeff i‖ ≤ s
    rw [add_sub_cancel_left]
    simp only [coeff_add, coeff_monomial, Real.norm_eq_abs]
    split_ifs <;> try omega
    all_goals dsimp only [s]; apply abs_le.mpr; constructor <;> nlinarith only [ha.1, ha.2, hb.1, hb.2,
      hsq, abs_nonneg α, abs_nonneg β, sq_nonneg α, sq_nonneg β]
  · intro i
    apply le_trans _ (mul_le_mul_of_nonneg_left hsize (by norm_num : (0 : ℝ) ≤ 8))
    rw [show ellipticAngularDerivative 4 q = _ from midpoint_rotation α β]
    simp only [coeff_add, coeff_monomial]
    split_ifs <;> try omega
    all_goals dsimp only [s]; apply abs_le.mpr; constructor <;> nlinarith only [ha.1, ha.2, hb.1, hb.2,
      hsq, abs_nonneg α, abs_nonneg β, sq_nonneg α, sq_nonneg β]

theorem midpointQuarticRow_degree (α β : ℝ) : (midpointQuarticRow α β).natDegree ≤ 4 := by
  apply (natDegree_add_le ..).trans (max_le _ _)
  · change (monomial 4 (1 / 4 : ℝ) + monomial 2 (1 / 2) + monomial 0 (1 / 4)).natDegree ≤ 4
    apply (natDegree_add_le ..).trans (max_le _ ((natDegree_monomial_le ..).trans (by decide)))
    exact (natDegree_add_le ..).trans (max_le (natDegree_monomial_le ..) ((natDegree_monomial_le ..).trans (by decide)))
  · apply (natDegree_add_le ..).trans (max_le _ ((natDegree_monomial_le ..).trans (by decide)))
    exact (natDegree_add_le ..).trans (max_le ((natDegree_monomial_le ..).trans (by decide)) ((natDegree_monomial_le ..).trans (by decide)))

theorem midpoint_angular_ceiling {α β : ℝ} (h : |α| + |β| ≤ 1) :
    ‖circleEval (ellipticAngularDerivative 4 (midpointQuarticRow α β))‖ ≤ 10 := by
  rw [circleEval_angular, norm_mul, norm_mul, norm_mul, midpoint_value]
  norm_num
  have H := norm_add_le (((α + (α ^ 2 + β ^ 2) / 4 : ℝ) : ℂ)) ((β : ℂ)*I)
  simp only [Complex.norm_real,Real.norm_eq_abs,norm_mul,Complex.norm_I,mul_one] at H
  have hs : α^2+β^2 ≤ 1 := by
    have hh := pow_le_pow_left₀ (add_nonneg (abs_nonneg α) (abs_nonneg β)) h 2
    nlinarith only [hh,sq_abs α,sq_abs β,mul_nonneg (abs_nonneg α) (abs_nonneg β)]
  have he := abs_add_le α ((α^2+β^2)/4)
  rw [abs_of_nonneg (by positivity : 0 ≤ (α^2+β^2)/4)] at he
  push_cast at H
  linarith only [H,he,h,hs]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
