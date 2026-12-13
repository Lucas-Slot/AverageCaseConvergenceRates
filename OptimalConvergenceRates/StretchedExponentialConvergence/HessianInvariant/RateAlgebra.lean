import OptimalConvergenceRates.StretchedExponentialConvergence.GevreyConvergence

/-! # Scaling the generic Gevrey rate constants -/

noncomputable section

namespace OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant

theorem derivativeDecayRate_mul {B x η : ℝ} (hB : 0 < B) (hx : 0 < x) :
    derivativeDecayRate (B * x) η =
      derivativeDecayRate B η / x ^ (1 / (1 + η)) := by
  unfold derivativeDecayRate
  rw [show 2 * (B * x) = (2 * B) * x by ring, Real.mul_rpow (by positivity) hx.le]
  ring

theorem gevreyRateScale_mul {B x η : ℝ} (hB : 0 < B) (hx : 0 < x)
    (hη : 0 ≤ η) :
    gevreyRateScale (B * x) η = gevreyRateScale B η * x := by
  have hd := derivativeDecayRate_pos (η := η) hB
  unfold gevreyRateScale
  rw [derivativeDecayRate_mul hB hx, div_div_eq_mul_div,
    show 2 * x ^ (1 / (1 + η)) / derivativeDecayRate B η =
      (2 / derivativeDecayRate B η) * x ^ (1 / (1 + η)) by ring,
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le,
    one_div_mul_cancel (by positivity : 1 + η ≠ 0), Real.rpow_one]

theorem polynomialAbsorptionConstant_div_rpow {a d γ x : ℝ}
    (ha : 0 ≤ a) (hd : 0 < d) (hγ : 0 < γ) (hx : 0 < x) :
    polynomialAbsorptionConstant a (d / x ^ γ) γ =
      polynomialAbsorptionConstant a d γ * x ^ a := by
  unfold polynomialAbsorptionConstant
  rw [show 2 * a / (d / x ^ γ * γ) = (2 * a / (d * γ)) * x ^ γ by
      simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
      ring,
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le,
    mul_div_cancel₀ a (ne_of_gt hγ)]

theorem gevreyAbsorption_mul_cube_le (n : ℕ) {B x η : ℝ}
    (hB : 0 < B) (hx : 1 ≤ x) (hη : 0 ≤ η) :
    polynomialAbsorptionConstant (3 * (n : ℝ) / 2)
      (derivativeDecayRate (B * x ^ 3) η) (1 / (1 + η)) ≤
      polynomialAbsorptionConstant (3 * (n : ℝ) / 2)
        (derivativeDecayRate B η) (1 / (1 + η)) * x ^ (5 * n) := by
  have hx₀ : 0 < x := lt_of_lt_of_le zero_lt_one hx
  rw [derivativeDecayRate_mul hB (by positivity),
    polynomialAbsorptionConstant_div_rpow (by positivity)
      (derivativeDecayRate_pos hB) (by positivity) (by positivity),
    ← Real.rpow_natCast_mul hx₀.le]
  apply mul_le_mul_of_nonneg_left _
    (show 0 ≤ polynomialAbsorptionConstant (3 * (n : ℝ) / 2)
      (derivativeDecayRate B η) (1 / (1 + η)) from
        (polynomialAbsorptionConstant_pos (by positivity)
          (derivativeDecayRate_pos hB) (by positivity)).le)
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le hx
  push_cast
  nlinarith [show (0 : ℝ) ≤ n by positivity]

theorem gevreyFourierBudget_scaled_le (n : ℕ) {C B x η : ℝ}
    (hC : 0 < C) (_hB : 0 < B) (hx : 1 ≤ x) :
    gevreyFourierBudget n (C * x ^ n) (B * x ^ 3) η ≤
      gevreyFourierBudget n C B η * x ^ (4 * n + 3) := by
  have hx₀ : 0 ≤ x := le_trans zero_le_one hx
  have hpow : 1 ≤ x ^ (3 * (n + 1)) := one_le_pow₀ hx
  have heq : x ^ (4 * n + 3) = x ^ n * (x ^ 3) ^ (n + 1) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  rw [heq]
  unfold gevreyFourierBudget
  rw [mul_pow]
  have hxpow := pow_nonneg hx₀ n
  rw [pow_mul] at hpow
  nlinarith only [mul_le_mul_of_nonneg_left hpow (mul_nonneg hC.le hxpow)]

theorem gevreyRateAmplitude_scaled_le (n : ℕ) {K C B x η : ℝ}
    (hK : 0 ≤ K) (hC : 0 < C) (hB : 0 < B) (hx : 1 ≤ x) (hη : 0 ≤ η) :
    gevreyRateAmplitude n (K * x ^ n) (C * x ^ n) (B * x ^ 3) η ≤
      gevreyRateAmplitude n K C B η * x ^ (11 * n + 3) := by
  have hx₀ : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hW := gevreyFourierBudget_scaled_le n (η := η) hC hB hx
  have hA := gevreyAbsorption_mul_cube_le n hB hx hη
  have hS := fourierShellConstant_nonneg n
  have hW₀ := (gevreyFourierBudget_pos n (η := η) hC hB.le).le
  have hP := (polynomialAbsorptionConstant_pos
    (show (0 : ℝ) ≤ 3 * n / 2 by positivity)
    (derivativeDecayRate_pos (η := η) hB) (by positivity : 0 < 1 / (1 + η))).le
  have hPscaled := (polynomialAbsorptionConstant_pos
    (show (0 : ℝ) ≤ 3 * n / 2 by positivity)
    (derivativeDecayRate_pos (η := η) (show 0 < B * x ^ 3 by positivity))
    (by positivity : 0 < 1 / (1 + η))).le
  unfold gevreyRateAmplitude gevreyRatePrefactor
  calc
    _ ≤ (2 * (K * x ^ n) * (gevreyFourierBudget n C B η * x ^ (4 * n + 3)) *
        (C * x ^ n) * fourierShellConstant n * (5 : ℝ) ^ ((n : ℝ) / 2)) *
        (polynomialAbsorptionConstant (3 * (n : ℝ) / 2)
          (derivativeDecayRate B η) (1 / (1 + η)) * x ^ (5 * n)) := by
      gcongr
    _ = _ := by
      have heq : x ^ n * x ^ (4 * n + 3) * x ^ n * x ^ (5 * n) =
          x ^ (11 * n + 3) := by
        rw [← pow_add, ← pow_add, ← pow_add]
        congr 1
        omega
      calc
        _ = (2 * K * gevreyFourierBudget n C B η * C * fourierShellConstant n *
            (5 : ℝ) ^ ((n : ℝ) / 2) * polynomialAbsorptionConstant (3 * (n : ℝ) / 2)
              (derivativeDecayRate B η) (1 / (1 + η))) *
            (x ^ n * x ^ (4 * n + 3) * x ^ n * x ^ (5 * n)) := by ring
        _ = _ := by rw [heq]

end OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant
