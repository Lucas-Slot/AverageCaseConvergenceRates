import OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant.SmallOrder
import OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant.RateAlgebra

/-!
# Uniform Hessian-parameter rate from scaled Gevrey factors

The constants precede the polynomial and the parameter `t`. The small-order
certificate removes the `t`-dependent threshold in Fourier optimization.
-/

noncomputable section

namespace OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant

/-- A real majorant for the optimized certificate degree at unit scale. -/
def scaledDegreeThreshold (n D : ℕ) (B η : ℝ) : ℝ :=
  2 * (n : ℝ) * (3 + (D : ℝ) + derivativeThreshold n B η)

/-- The decay coefficient after conversion to full weighted certificate degree. -/
def uniformDecayConstant (n : ℕ) (ξ B : ℝ) : ℝ :=
  (1 / (4 * (n : ℝ) * gevreyRateScale B (gevreyExcess ξ))) ^ (1 - ξ)

/-- The larger of the asymptotic amplitude and the cost of covering the initial orders. -/
def uniformRateAmplitude (n D : ℕ) (U ξ K C B : ℝ) : ℝ :=
  max (gevreyRateAmplitude n K C B (gevreyExcess ξ))
    (U * Real.exp (uniformDecayConstant n ξ B *
      scaledDegreeThreshold n D B (gevreyExcess ξ) ^ (1 - ξ)))

theorem scaledDegreeThreshold_pos {n : ℕ} (D : ℕ) {B η : ℝ}
    (hn : 1 ≤ n) (hB : 0 < B) : 0 < scaledDegreeThreshold n D B η := by
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hT := derivativeThreshold_pos n hB (η := η)
  unfold scaledDegreeThreshold
  positivity

theorem uniformDecayConstant_pos {n : ℕ} (ξ : ℝ) {B : ℝ}
    (hn : 1 ≤ n) (hB : 0 < B) : 0 < uniformDecayConstant n ξ B := by
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hL := gevreyRateScale_pos (η := gevreyExcess ξ) hB
  unfold uniformDecayConstant
  positivity

theorem uniformRateAmplitude_pos {n D : ℕ} {U ξ K C B : ℝ}
    (hn : 1 ≤ n) (hK : 0 < K) (hC : 0 < C) (hB : 0 < B)
    (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1 / 2) :
    0 < uniformRateAmplitude n D U ξ K C B :=
  (gevreyRateAmplitude_pos hn hK hC hB (gevreyExcess_pos hξ₀ hξ₁).le).trans_le
    (le_max_left _ _)

theorem gevreyStartingDegree_scaled_le (n D : ℕ) {B x η : ℝ}
    (hB : 0 < B) (hx : 1 ≤ x) :
    ((2 * n * gevreyStartingBandwidth n D (B * x ^ 3) η : ℕ) : ℝ) ≤
      scaledDegreeThreshold n D B η * x ^ 3 := by
  have hx₀ : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hx₃ : 1 ≤ x ^ 3 := one_le_pow₀ hx
  have hT := derivativeThreshold_pos n hB (η := η)
  have hTx : derivativeThreshold n (B * x ^ 3) η = derivativeThreshold n B η * x ^ 3 := by
    unfold derivativeThreshold
    ring
  have hceil := (Nat.ceil_lt_add_one
    (derivativeThreshold_pos n (show 0 < B * x ^ 3 by positivity) (η := η)).le).le
  rw [hTx] at hceil
  have hbound : (gevreyStartingBandwidth n D (B * x ^ 3) η : ℝ) ≤
      (3 + (D : ℝ) + derivativeThreshold n B η) * x ^ 3 := by
    unfold gevreyStartingBandwidth derivativeThresholdOrder
    push_cast
    apply max_le
    · nlinarith [show (0 : ℝ) ≤ D by positivity]
    · apply max_le
      · nlinarith [show (0 : ℝ) ≤ D by positivity]
      · rw [hTx]
        nlinarith [show (0 : ℝ) ≤ D by positivity]
  push_cast
  exact (mul_le_mul_of_nonneg_left hbound (by positivity : (0 : ℝ) ≤ 2 * n)).trans_eq
    (by unfold scaledDegreeThreshold; ring)

theorem scaledOrderError_le {n R : ℕ} {K C B x ξ : ℝ}
    (hn : 1 ≤ n) (hK : 0 ≤ K) (hC : 0 < C) (hB : 0 < B) (hx : 1 ≤ x)
    (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1 / 2) (hR : 4 * n ≤ R) :
    orderError n R
      (gevreyRateAmplitude n (K * x ^ n) (C * x ^ n) (B * x ^ 3) (gevreyExcess ξ))
      (gevreyRateScale (B * x ^ 3) (gevreyExcess ξ)) ξ ≤
      gevreyRateAmplitude n K C B (gevreyExcess ξ) * x ^ (11 * n + 3) *
        Real.exp (-uniformDecayConstant n ξ B * ((R : ℝ) / x ^ 3) ^ (1 - ξ)) := by
  have hx₀ : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hη : 0 ≤ gevreyExcess ξ := (gevreyExcess_pos hξ₀ hξ₁).le
  have hA := gevreyRateAmplitude_nonneg n
    (mul_nonneg hK (pow_nonneg hx₀.le n))
    (show 0 < C * x ^ n by positivity) (show 0 < B * x ^ 3 by positivity) hη
  have hL₀ := gevreyRateScale_pos (η := gevreyExcess ξ) hB
  have hL := gevreyRateScale_pos (η := gevreyExcess ξ) (show 0 < B * x ^ 3 by positivity)
  refine (orderError_le_direct hn hR hA hL (by linarith)).trans ?_
  apply (mul_le_mul_of_nonneg_right
    (gevreyRateAmplitude_scaled_le n hK hC hB hx hη) (Real.exp_pos _).le).trans_eq
  rw [gevreyRateScale_mul hB (by positivity) hη]
  congr 1
  congr 1
  unfold uniformDecayConstant
  rw [show (R : ℝ) / (4 * (n : ℝ) * (gevreyRateScale B (gevreyExcess ξ) * x ^ 3)) =
      (1 / (4 * (n : ℝ) * gevreyRateScale B (gevreyExcess ξ))) * ((R : ℝ) / x ^ 3) by
        ring,
    Real.mul_rpow (by positivity) (by positivity)]
  ring

theorem boundedGap_le_scaledError {U A c H z x γ : ℝ} (k : ℕ)
    (hU : 0 ≤ U) (hc : 0 ≤ c) (hz : 0 ≤ z) (hzH : z ≤ H)
    (hx : 1 ≤ x) (hγ : 0 ≤ γ) (hA : U * Real.exp (c * H ^ γ) ≤ A) :
    U ≤ A * x ^ k * Real.exp (-c * z ^ γ) := by
  have hA₀ : 0 ≤ A := (mul_nonneg hU (Real.exp_pos _).le).trans hA
  have hpow : 1 ≤ x ^ k := one_le_pow₀ hx
  have hfirst : U * Real.exp (c * H ^ γ) ≤ A * x ^ k :=
    hA.trans (by nlinarith)
  have hexp : Real.exp (-c * H ^ γ) ≤ Real.exp (-c * z ^ γ) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hz hzH hγ) hc
    linarith
  calc
    U = (U * Real.exp (c * H ^ γ)) * Real.exp (-c * H ^ γ) := by
      rw [mul_assoc, ← Real.exp_add]
      simp
    _ ≤ A * x ^ k * Real.exp (-c * z ^ γ) :=
      mul_le_mul hfirst hexp (Real.exp_pos _).le (mul_nonneg hA₀ (by positivity))

/-- Uniform rate at every fixed admissible degree, stated with inverse scale `x ≥ 1`. -/
theorem scaledFactors_hierarchy_rate {n N D R : ℕ} {U ξ K C B x : ℝ}
    (p : MvPolynomial (Fin n) ℝ) (g : Fin N → C(UnitAddTorus (Fin n), ℂ))
    (hn : 1 ≤ n) (hD : p.totalDegree ≤ D) (hU : 0 < U)
    (hbudget : centeredCubeFourierNorm p ≤ U)
    (hK : 0 < K) (hC : 0 < C) (hB : 0 < B) (hx : 1 ≤ x)
    (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1 / 2)
    (hNK : (N : ℝ) ≤ K * x ^ n)
    (hG : ∀ a, HasTorusGevreyBound (g a) (gevreyExcess ξ) (C * x ^ n) (B * x ^ 3))
    (hfactor : ∀ y, cosineLift p y - polyMin p = ∑ a, ‖g a y‖ ^ 2)
    (hR : fixedStartingDegree n D ≤ R) :
    ∃ b : ℝ, lasserre_bound_box_preo p R = (b : WithBot ℝ) ∧
      0 ≤ polyMin p - b ∧
      polyMin p - b ≤ uniformRateAmplitude n D U ξ K C B * x ^ (11 * n + 3) *
        Real.exp (-uniformDecayConstant n ξ B * ((R : ℝ) / x ^ 3) ^ (1 - ξ)) := by
  have hx₀ : 0 < x := lt_of_lt_of_le zero_lt_one hx
  by_cases hlarge : 2 * n * gevreyStartingBandwidth n D (B * x ^ 3) (gevreyExcess ξ) ≤ R
  · obtain ⟨b, hb, hnonneg, herr⟩ := gevreyFactors_hierarchy_rate_xi p g hn hNK
      (show 0 < C * x ^ n by positivity) (show 0 < B * x ^ 3 by positivity)
      hξ₀ hξ₁ hG hD hfactor hlarge
    have hR₄ : 4 * n ≤ R := by
      have := Nat.mul_le_mul_left (2 * n)
        (two_le_gevreyStartingBandwidth n D (B * x ^ 3) (gevreyExcess ξ))
      omega
    refine ⟨b, hb, hnonneg, herr.trans ((scaledOrderError_le hn hK.le hC hB hx
      hξ₀ hξ₁ hR₄).trans ?_)⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hx₀.le _))
      (Real.exp_pos _).le
  · obtain ⟨b, hb, hnonneg, herr⟩ := centeredBudget_hierarchy p hD hbudget hR
    refine ⟨b, hb, hnonneg, herr.trans ?_⟩
    have hsmall : (R : ℝ) ≤ scaledDegreeThreshold n D B (gevreyExcess ξ) * x ^ 3 :=
      (Nat.cast_le.mpr (show R ≤ 2 * n * gevreyStartingBandwidth n D
        (B * x ^ 3) (gevreyExcess ξ) by omega)).trans
        (gevreyStartingDegree_scaled_le n D hB hx)
    exact boundedGap_le_scaledError (11 * n + 3) hU.le
      (uniformDecayConstant_pos ξ hn hB).le (by positivity)
      ((div_le_iff₀ (pow_pos hx₀ 3)).2 hsmall) hx (by linarith) (le_max_right _ _)

/-- Factors with count/amplitude of order `t⁻ⁿ` and derivative base of order `t⁻³`
give the uniform rate, with no Hessian-dependent restriction on certificate degree. -/
theorem uniformFactors_hierarchy_rate {n N D R : ℕ} {U ξ K C B t : ℝ}
    (p : MvPolynomial (Fin n) ℝ) (g : Fin N → C(UnitAddTorus (Fin n), ℂ))
    (hn : 1 ≤ n) (hD : p.totalDegree ≤ D) (hU : 0 < U)
    (hbudget : centeredCubeFourierNorm p ≤ U)
    (hK : 0 < K) (hC : 0 < C) (hB : 0 < B) (ht : 0 < t) (ht₁ : t ≤ 1)
    (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1 / 2)
    (hNK : (N : ℝ) ≤ K / t ^ n)
    (hG : ∀ a, HasTorusGevreyBound (g a) (gevreyExcess ξ) (C / t ^ n) (B / t ^ 3))
    (hfactor : ∀ y, cosineLift p y - polyMin p = ∑ a, ‖g a y‖ ^ 2)
    (hR : fixedStartingDegree n D ≤ R) :
    ∃ b : ℝ, lasserre_bound_box_preo p R = (b : WithBot ℝ) ∧
      0 ≤ polyMin p - b ∧
      polyMin p - b ≤ uniformRateAmplitude n D U ξ K C B / t ^ (11 * n + 3) *
        Real.exp (-uniformDecayConstant n ξ B * ((R : ℝ) * t ^ 3) ^ (1 - ξ)) := by
  have hx : 1 ≤ t⁻¹ := (one_le_inv₀ ht).2 ht₁
  have hNK' : (N : ℝ) ≤ K * (t⁻¹) ^ n := by
    simpa only [div_eq_mul_inv, inv_pow] using hNK
  have hG' : ∀ a, HasTorusGevreyBound (g a) (gevreyExcess ξ)
      (C * (t⁻¹) ^ n) (B * (t⁻¹) ^ 3) := by
    simpa only [div_eq_mul_inv, inv_pow] using hG
  simpa only [div_eq_mul_inv, inv_pow, inv_inv] using
    scaledFactors_hierarchy_rate p g hn hD hU hbudget hK hC hB hx hξ₀ hξ₁ hNK' hG'
      hfactor hR

end OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant
