import OptimalConvergenceRates.StretchedExponentialConvergence.FourierApproximation
import OptimalConvergenceRates.StretchedExponentialConvergence.GevreyCalculus
import OptimalConvergenceRates.StretchedExponentialConvergence.OrderOptimization

/-!
# Explicit convergence from Gevrey sum-of-squares factors

The constants depend only on dimension, a degree bound, a real factor-count budget,
and common Gevrey amplitude, base, and excess. Integer derivative optimization and
polynomial absorption retain the exponent `1 / (1 + η)`.
-/

noncomputable section

namespace OptimalConvergenceRates.StretchedExponentialConvergence

open UnitAddTorus MeasureTheory

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Uniform coordinate Gevrey control of the actual smooth periodic real lift. -/
structure HasTorusGevreyBound {n : ℕ} (g : C(UnitAddTorus (Fin n), ℂ))
    (η C B : ℝ) : Prop where
  smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) (torusRealLift g)
  bound : ∀ (k : ℕ) (j : Fin n) (y : Fin n → ℝ) (t : ℝ),
    ‖iteratedDeriv k (fun v ↦ torusRealLift g (Function.update y j v)) t‖ ≤
      C * B ^ k * gevreyWeight η k

/-- Dimension-only factor in signed sup-norm shell counting. -/
def fourierShellConstant (n : ℕ) : ℝ := 2 * (n : ℝ) * 3 ^ (n - 1)

theorem fourierShellConstant_nonneg (n : ℕ) : 0 ≤ fourierShellConstant n := by
  unfold fourierShellConstant
  positivity

theorem fourierShellConstant_pos {n : ℕ} (hn : 1 ≤ n) : 0 < fourierShellConstant n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  unfold fourierShellConstant
  positivity

/-- Fourier norm budget supplied by order zero and the fixed derivative order `n+1`. -/
def gevreyFourierBudget (n : ℕ) (C B η : ℝ) : ℝ :=
  C * (1 + 2 * fourierShellConstant n * B ^ (n + 1) * gevreyWeight η (n + 1))

theorem gevreyFourierBudget_pos (n : ℕ) {C B η : ℝ} (hC : 0 < C) (hB : 0 ≤ B) :
    0 < gevreyFourierBudget n C B η := by
  have hS := fourierShellConstant_nonneg n
  have hG := gevreyWeight_pos η (n + 1)
  unfold gevreyFourierBudget
  positivity

namespace HasTorusGevreyBound

variable {n : ℕ} {g : C(UnitAddTorus (Fin n), ℂ)} {η C B : ℝ}

theorem norm_le (h : HasTorusGevreyBound g η C B) (hn : 1 ≤ n)
    (x : UnitAddTorus (Fin n)) : ‖g x‖ ≤ C := by
  obtain ⟨y, rfl⟩ := torus_coe_surjective n x
  let j : Fin n := ⟨0, by omega⟩
  simpa only [iteratedDeriv_zero, Function.update_eq_self, pow_zero, mul_one,
    gevreyWeight_zero, torusRealLift] using h.bound 0 j y (y j)

theorem norm_mFourierCoeff_le (h : HasTorusGevreyBound g η C B) (hn : 1 ≤ n)
    (ω : Fin n → ℤ) : ‖mFourierCoeff g ω‖ ≤ C := by
  have hb := norm_integral_le_of_norm_le_const
    (μ := (volume : Measure (UnitAddTorus (Fin n))))
    (f := fun y ↦ mFourier (-ω) y * g y) (C := C)
    (Filter.Eventually.of_forall (fun y ↦ by
      simpa only [norm_mul, norm_mFourier_apply, one_mul] using h.norm_le hn y))
  simpa [mFourierCoeff, smul_eq_mul] using hb

/-- Discarding the beneficial period-normalization factor gives a simpler common base. -/
theorem norm_mFourierCoeff_le_radius (h : HasTorusGevreyBound g η C B)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (k : ℕ) (ω : Fin n → ℤ) (hω : ω ≠ 0) :
    ‖mFourierCoeff g ω‖ ≤
      (C * B ^ k * gevreyWeight η k) * (frequencyRadius ω : ℝ) ^ (-(k : ℝ)) := by
  have hraw := norm_mFourierCoeff_le_radius_of_coordinate_iteratedDeriv g.continuous k
    (coordinateLift_contDiff_of_realLift h.smooth)
    (fun j ↦ coordinateLift_bound_of_realLift j (fun y t _ ↦ h.bound k j y t)) ω hω
  apply hraw.trans
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  apply div_le_self
  · exact mul_nonneg (mul_nonneg hC (pow_nonneg hB _)) (gevreyWeight_pos η k).le
  · apply one_le_pow₀
    have hpi := Real.pi_gt_three
    linarith

theorem summable_norm (h : HasTorusGevreyBound g η C B) (hn : 1 ≤ n)
    (hC : 0 ≤ C) (hB : 0 ≤ B) : Summable (fun ω ↦ ‖mFourierCoeff g ω‖) := by
  apply summable_norm_of_coeff_decay (k := n + 1) hn le_rfl
    (show 0 ≤ C * B ^ (n + 1) * gevreyWeight η (n + 1) from
      mul_nonneg (mul_nonneg hC (pow_nonneg hB _)) (gevreyWeight_pos η _).le)
  exact h.norm_mFourierCoeff_le_radius hC hB (n + 1)

theorem fourierL1Norm_le (h : HasTorusGevreyBound g η C B) (hn : 1 ≤ n)
    (hC : 0 ≤ C) (hB : 0 ≤ B) : fourierL1Norm g ≤ gevreyFourierBudget n C B η := by
  have hraw := tsum_norm_le_of_coeff_decay (k := n + 1) hn le_rfl
    (show 0 ≤ C * B ^ (n + 1) * gevreyWeight η (n + 1) from
      mul_nonneg (mul_nonneg hC (pow_nonneg hB _)) (gevreyWeight_pos η _).le)
    (h.norm_mFourierCoeff_le_radius hC hB (n + 1))
  have hzero := h.norm_mFourierCoeff_le hn 0
  unfold fourierL1Norm gevreyFourierBudget fourierShellConstant
  nlinarith

/-- Every admissible natural derivative order yields the tail used by integer optimization. -/
theorem coefficientTailNorm_le_order (h : HasTorusGevreyBound g η C B)
    (hn : 1 ≤ n) (hC : 0 ≤ C) (hB : 0 ≤ B) (hη : 0 ≤ η)
    {s k : ℕ} (hs : 1 ≤ s) (hk : n + 1 ≤ k) :
    coefficientTailNorm (mFourierCoeff g) s ≤
      (C * fourierShellConstant n) * (s : ℝ) ^ n * (B / s) ^ k *
        (k : ℝ) ^ ((1 + η) * (k : ℝ)) / ((k : ℝ) - n) := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hraw := coefficientTailNorm_le_of_coeff_decay hn hk hs
    (show 0 ≤ C * B ^ k * gevreyWeight η k from
      mul_nonneg (mul_nonneg hC (pow_nonneg hB _)) (gevreyWeight_pos η k).le)
    (h.norm_mFourierCoeff_le_radius hC hB k)
  have heq : (C * B ^ k * gevreyWeight η k) * fourierShellConstant n *
      (s : ℝ) ^ ((n : ℝ) - k) =
      (C * fourierShellConstant n) * (s : ℝ) ^ n * (B / s) ^ k * gevreyWeight η k := by
    rw [Real.rpow_sub hs', Real.rpow_natCast, Real.rpow_natCast, div_pow]
    ring
  change coefficientTailNorm _ s ≤
    (C * B ^ k * gevreyWeight η k) * fourierShellConstant n *
      (s : ℝ) ^ ((n : ℝ) - k) / ((k : ℝ) - n) at hraw
  rw [heq] at hraw
  apply hraw.trans
  apply div_le_div_of_nonneg_right _ ((derivativeOrder_gap_ge_one hk).trans' (by norm_num))
  apply mul_le_mul_of_nonneg_left (gevreyWeight_le_order_rpow hη k)
  exact mul_nonneg (mul_nonneg (mul_nonneg hC (fourierShellConstant_nonneg n))
    (pow_nonneg hs'.le _)) (pow_nonneg (div_nonneg hB hs'.le) _)

/-- Explicit stretched-exponential tail before absorbing the dimension polynomial. -/
theorem coefficientTailNorm_le_exp (h : HasTorusGevreyBound g η C B)
    (hn : 1 ≤ n) (hC : 0 ≤ C) (hB : 0 < B) (hη : 0 ≤ η)
    {s : ℕ} (hs : 1 ≤ s) (hthreshold : derivativeThreshold n B η ≤ (s : ℝ)) :
    coefficientTailNorm (mFourierCoeff g) s ≤
      (C * fourierShellConstant n) * (s : ℝ) ^ n *
        Real.exp (-derivativeDecayRate B η * (s : ℝ) ^ (1 / (1 + η))) := by
  have hraw := optimize_derivative_bound n
    (mul_nonneg hC (fourierShellConstant_nonneg n)) hB hη hthreshold
    (fun k hk ↦ h.coefficientTailNorm_le_order hn hC hB.le hη hs hk)
  simpa only [derivativeDecayRate_mul_rpow (Nat.cast_nonneg s) hB] using hraw

end HasTorusGevreyBound

/-- Explicit factor multiplying the polynomial loss before absorption. -/
def gevreyRatePrefactor (n : ℕ) (K C B η : ℝ) : ℝ :=
  2 * K * gevreyFourierBudget n C B η * C * fourierShellConstant n *
    (5 : ℝ) ^ ((n : ℝ) / 2)

/-- Explicit amplitude after absorbing the `s^(3*n/2)` loss. -/
def gevreyRateAmplitude (n : ℕ) (K C B η : ℝ) : ℝ :=
  gevreyRatePrefactor n K C B η *
    polynomialAbsorptionConstant (3 * (n : ℝ) / 2) (derivativeDecayRate B η) (1 / (1 + η))

/-- Scale corresponding to the remaining half of the optimized decay. -/
def gevreyRateScale (B η : ℝ) : ℝ :=
  (2 / derivativeDecayRate B η) ^ (1 + η)

/-- A conservative explicit bandwidth threshold covering degree, floor conversion,
and optimization. -/
def gevreyStartingBandwidth (n D : ℕ) (B η : ℝ) : ℕ :=
  max 2 (max D (derivativeThresholdOrder n B η))

/-- Stretched-exponential error expressed in the canonical bandwidth. -/
def gevreyRateError (n s : ℕ) (K C B η : ℝ) : ℝ :=
  gevreyRateAmplitude n K C B η *
    Real.exp (-((s : ℝ) / gevreyRateScale B η) ^ (1 / (1 + η)))

theorem gevreyRatePrefactor_nonneg (n : ℕ) {K C B η : ℝ}
    (hK : 0 ≤ K) (hC : 0 < C) (hB : 0 ≤ B) : 0 ≤ gevreyRatePrefactor n K C B η := by
  have hW := (gevreyFourierBudget_pos n (η := η) hC hB).le
  have hS := fourierShellConstant_nonneg n
  unfold gevreyRatePrefactor
  positivity

theorem gevreyRateAmplitude_pos {n : ℕ} {K C B η : ℝ}
    (hn : 1 ≤ n) (hK : 0 < K) (hC : 0 < C) (hB : 0 < B) (hη : 0 ≤ η) :
    0 < gevreyRateAmplitude n K C B η := by
  have hW := gevreyFourierBudget_pos n (η := η) hC hB.le
  have hS := fourierShellConstant_pos hn
  have hAbs := polynomialAbsorptionConstant_pos (by positivity : 0 ≤ 3 * (n : ℝ) / 2)
    (derivativeDecayRate_pos (η := η) hB) (by positivity : 0 < 1 / (1 + η))
  unfold gevreyRateAmplitude gevreyRatePrefactor
  positivity

theorem gevreyRateAmplitude_nonneg (n : ℕ) {K C B η : ℝ}
    (hK : 0 ≤ K) (hC : 0 < C) (hB : 0 < B) (hη : 0 ≤ η) :
    0 ≤ gevreyRateAmplitude n K C B η :=
  mul_nonneg (gevreyRatePrefactor_nonneg n hK hC hB.le)
    (polynomialAbsorptionConstant_pos (by positivity) (derivativeDecayRate_pos hB)
      (by positivity)).le

theorem gevreyRateScale_pos {B η : ℝ} (hB : 0 < B) : 0 < gevreyRateScale B η :=
  Real.rpow_pos_of_pos (div_pos (by norm_num) (derivativeDecayRate_pos hB)) _

theorem gevreyRateScale_rpow {B η : ℝ} (hB : 0 < B) (hη : 0 ≤ η) :
    gevreyRateScale B η ^ (1 / (1 + η)) = 2 / derivativeDecayRate B η := by
  rw [gevreyRateScale, ← Real.rpow_mul
    (div_nonneg (by norm_num) (derivativeDecayRate_pos hB).le)]
  rw [mul_one_div_cancel (by linarith : 1 + η ≠ 0), Real.rpow_one]

theorem gevreyRateError_eq_decay (n s : ℕ) {K C B η : ℝ} (hB : 0 < B) (hη : 0 ≤ η) :
    gevreyRateError n s K C B η = gevreyRateAmplitude n K C B η *
      Real.exp (-(derivativeDecayRate B η / 2) * (s : ℝ) ^ (1 / (1 + η))) := by
  unfold gevreyRateError
  rw [Real.div_rpow (Nat.cast_nonneg s) (gevreyRateScale_pos hB).le,
    gevreyRateScale_rpow hB hη]
  congr 2
  rw [div_div_eq_mul_div]
  ring

theorem two_le_gevreyStartingBandwidth (n D : ℕ) (B η : ℝ) :
    2 ≤ gevreyStartingBandwidth n D B η := le_max_left _ _

theorem degree_le_gevreyStartingBandwidth (n D : ℕ) (B η : ℝ) :
    D ≤ gevreyStartingBandwidth n D B η := (le_max_left _ _).trans (le_max_right _ _)

theorem derivativeThreshold_le_gevreyStartingBandwidth (n D : ℕ) (B η : ℝ) :
    derivativeThreshold n B η ≤ (gevreyStartingBandwidth n D B η : ℝ) := by
  apply derivativeThreshold_le_of_order
  exact (le_max_right _ _).trans (le_max_right _ _)

/-- The finite residual cardinality loss and factor-count budget have exactly the asserted power. -/
theorem gevrey_residual_bound_le {n N s : ℕ} {K C B η : ℝ}
    (hs : 1 ≤ s) (hNK : (N : ℝ) ≤ K) (hC : 0 < C) (hB : 0 < B) (hη : 0 ≤ η) :
    Real.sqrt (((4 * s + 1) ^ n : ℕ) : ℝ) *
      (2 * ∑ _a : Fin N, gevreyFourierBudget n C B η *
        ((C * fourierShellConstant n) * (s : ℝ) ^ n *
          Real.exp (-derivativeDecayRate B η * (s : ℝ) ^ (1 / (1 + η))))) ≤
      gevreyRateError n s K C B η := by
  have hK : 0 ≤ K := (Nat.cast_nonneg N).trans hNK
  have hW := (gevreyFourierBudget_pos n (η := η) hC hB.le).le
  have hS := fourierShellConstant_nonneg n
  have hs' : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hExp := (Real.exp_pos (-derivativeDecayRate B η * (s : ℝ) ^ (1 / (1 + η)))).le
  have hcount :
      (2 * ∑ _a : Fin N, gevreyFourierBudget n C B η *
        ((C * fourierShellConstant n) * (s : ℝ) ^ n *
          Real.exp (-derivativeDecayRate B η * (s : ℝ) ^ (1 / (1 + η))))) ≤
      2 * K * gevreyFourierBudget n C B η * C * fourierShellConstant n * (s : ℝ) ^ n *
        Real.exp (-derivativeDecayRate B η * (s : ℝ) ^ (1 / (1 + η))) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_right hNK
      (show 0 ≤ gevreyFourierBudget n C B η * ((C * fourierShellConstant n) *
        (s : ℝ) ^ n * Real.exp (-derivativeDecayRate B η * (s : ℝ) ^ (1 / (1 + η)))) by
          positivity)]
  have hpow : (s : ℝ) ^ ((n : ℝ) / 2) * (s : ℝ) ^ n = (s : ℝ) ^ (3 * (n : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hs']
    congr 1
    ring
  calc
    _ ≤ ((5 : ℝ) ^ ((n : ℝ) / 2) * (s : ℝ) ^ ((n : ℝ) / 2)) *
        (2 * K * gevreyFourierBudget n C B η * C * fourierShellConstant n * (s : ℝ) ^ n *
          Real.exp (-derivativeDecayRate B η * (s : ℝ) ^ (1 / (1 + η)))) := by
      exact mul_le_mul (sqrt_residual_box_card_le n hs) hcount (by positivity) (by positivity)
    _ = gevreyRatePrefactor n K C B η *
        ((s : ℝ) ^ (3 * (n : ℝ) / 2) *
          Real.exp (-derivativeDecayRate B η * (s : ℝ) ^ (1 / (1 + η)))) := by
      rw [← hpow]
      unfold gevreyRatePrefactor
      ring
    _ ≤ gevreyRatePrefactor n K C B η *
        (polynomialAbsorptionConstant (3 * (n : ℝ) / 2) (derivativeDecayRate B η)
          (1 / (1 + η)) *
          Real.exp (-(derivativeDecayRate B η / 2) * (s : ℝ) ^ (1 / (1 + η)))) := by
      apply mul_le_mul_of_nonneg_left
        (polynomial_prefactor_absorption hs'.le (by positivity)
          (derivativeDecayRate_pos hB) (by positivity))
        (gevreyRatePrefactor_nonneg n hK hC hB.le)
    _ = _ := by rw [gevreyRateError_eq_decay n s hB hη, gevreyRateAmplitude]; ring

/-- Smooth Gevrey factors give a certificate with fully parameter-only amplitude and scale. -/
theorem gevreyFactors_to_boxPreordering {n N D s : ℕ} {K C B η : ℝ}
    (p : MvPolynomial (Fin n) ℝ) (g : Fin N → C(UnitAddTorus (Fin n), ℂ))
    (hn : 1 ≤ n) (hNK : (N : ℝ) ≤ K) (hC : 0 < C) (hB : 0 < B) (hη : 0 ≤ η)
    (hG : ∀ a, HasTorusGevreyBound (g a) η C B) (hD : p.totalDegree ≤ D)
    (hfactor : ∀ y, cosineLift p y = ∑ a, ‖g a y‖ ^ 2)
    (hs : gevreyStartingBandwidth n D B η ≤ s) :
    p + MvPolynomial.C (gevreyRateError n s K C B η) ∈ BoxPreordering n (2 * n * s) := by
  have hs₂ := (two_le_gevreyStartingBandwidth n D B η).trans hs
  have hs₁ : 1 ≤ s := by omega
  have hdegree : p.totalDegree ≤ 2 * s := by
    have h := (degree_le_gevreyStartingBandwidth n D B η).trans hs
    omega
  have hthreshold : derivativeThreshold n B η ≤ (s : ℝ) :=
    (derivativeThreshold_le_gevreyStartingBandwidth n D B η).trans (Nat.cast_le.mpr hs)
  have hcert := fourierTruncation_to_boxPreordering_of_bounds p g
    (fun _ ↦ gevreyFourierBudget n C B η)
    (fun _ ↦ (C * fourierShellConstant n) * (s : ℝ) ^ n *
      Real.exp (-derivativeDecayRate B η * (s : ℝ) ^ (1 / (1 + η))))
    (fun a ↦ (hG a).summable_norm hn hC.le hB.le)
    (fun a ↦ (hG a).fourierL1Norm_le hn hC.le hB.le)
    (fun a ↦ (hG a).coefficientTailNorm_le_exp hn hC.le hB hη hs₁ hthreshold)
    hdegree hfactor
  exact boxPreordering_add_constant_mono hcert (gevrey_residual_bound_le hs₁ hNK hC hB hη)

/-- Canonical total-degree version using `s = R / (2*n)`. -/
theorem gevreyFactors_certificate_order {n N D R : ℕ} {K C B η : ℝ}
    (p : MvPolynomial (Fin n) ℝ) (g : Fin N → C(UnitAddTorus (Fin n), ℂ))
    (hn : 1 ≤ n) (hNK : (N : ℝ) ≤ K) (hC : 0 < C) (hB : 0 < B) (hη : 0 ≤ η)
    (hG : ∀ a, HasTorusGevreyBound (g a) η C B) (hD : p.totalDegree ≤ D)
    (hfactor : ∀ y, cosineLift p y = ∑ a, ‖g a y‖ ^ 2)
    (hR : 2 * n * gevreyStartingBandwidth n D B η ≤ R) :
    p + MvPolynomial.C (gevreyRateError n (truncationOrder n R) K C B η) ∈
      BoxPreordering n R :=
  box_preordering_mono (truncationOrder_degree_le n R)
    (gevreyFactors_to_boxPreordering p g hn hNK hC hB hη hG hD hfactor
      (le_truncationOrder (by omega) hR))

/-- Substitution of the requested exponent gives exactly `1-ξ`. -/
theorem gevreyFactors_certificate_order_xi {n N D R : ℕ} {K C B ξ : ℝ}
    (p : MvPolynomial (Fin n) ℝ) (g : Fin N → C(UnitAddTorus (Fin n), ℂ))
    (hn : 1 ≤ n) (hNK : (N : ℝ) ≤ K) (hC : 0 < C) (hB : 0 < B)
    (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1 / 2)
    (hG : ∀ a, HasTorusGevreyBound (g a) (gevreyExcess ξ) C B) (hD : p.totalDegree ≤ D)
    (hfactor : ∀ y, cosineLift p y = ∑ a, ‖g a y‖ ^ 2)
    (hR : 2 * n * gevreyStartingBandwidth n D B (gevreyExcess ξ) ≤ R) :
    p + MvPolynomial.C (orderError n R
      (gevreyRateAmplitude n K C B (gevreyExcess ξ))
      (gevreyRateScale B (gevreyExcess ξ)) ξ) ∈ BoxPreordering n R := by
  simpa only [gevreyRateError, orderError, inv_one_add_gevreyExcess hξ₁] using
    gevreyFactors_certificate_order p g hn hNK hC hB (gevreyExcess_pos hξ₀ hξ₁).le
      hG hD hfactor hR

/-- The canonical integer-bandwidth error is bounded by an explicit expression in total degree. -/
theorem gevreyRateError_le_direct {n R : ℕ} {K C B η : ℝ}
    (hn : 0 < n) (hR : 4 * n ≤ R) (hK : 0 ≤ K) (hC : 0 < C)
    (hB : 0 < B) (hη : 0 ≤ η) :
    gevreyRateError n (truncationOrder n R) K C B η ≤ gevreyRateAmplitude n K C B η *
      Real.exp (-((R : ℝ) / (4 * (n : ℝ) * gevreyRateScale B η)) ^ (1 / (1 + η))) := by
  have hγ : 0 < 1 / (1 + η) := by positivity
  have h := orderError_le_direct (A := gevreyRateAmplitude n K C B η)
    (L := gevreyRateScale B η) (ξ := 1 - 1 / (1 + η)) hn hR
    (gevreyRateAmplitude_nonneg n hK hC hB hη) (gevreyRateScale_pos hB) (by linarith)
  simpa only [orderError, gevreyRateError, show 1 - (1 - 1 / (1 + η)) = 1 / (1 + η) by ring]
    using h

/-- A direct-in-total-degree certificate with the same explicit amplitude and scale. -/
theorem gevreyFactors_certificate_direct {n N D R : ℕ} {K C B η : ℝ}
    (p : MvPolynomial (Fin n) ℝ) (g : Fin N → C(UnitAddTorus (Fin n), ℂ))
    (hn : 1 ≤ n) (hNK : (N : ℝ) ≤ K) (hC : 0 < C) (hB : 0 < B) (hη : 0 ≤ η)
    (hG : ∀ a, HasTorusGevreyBound (g a) η C B) (hD : p.totalDegree ≤ D)
    (hfactor : ∀ y, cosineLift p y = ∑ a, ‖g a y‖ ^ 2)
    (hR : 2 * n * gevreyStartingBandwidth n D B η ≤ R) :
    p + MvPolynomial.C (gevreyRateAmplitude n K C B η *
      Real.exp (-((R : ℝ) / (4 * (n : ℝ) * gevreyRateScale B η)) ^ (1 / (1 + η)))) ∈
      BoxPreordering n R := by
  have hR' : 4 * n ≤ R := by
    have h := Nat.mul_le_mul_left (2 * n) (two_le_gevreyStartingBandwidth n D B η)
    omega
  exact boxPreordering_add_constant_mono
    (gevreyFactors_certificate_order p g hn hNK hC hB hη hG hD hfactor hR)
    (gevreyRateError_le_direct (by omega) hR' ((Nat.cast_nonneg N).trans hNK) hC hB hη)

/-- Centered form for the original polynomial and its actual cube minimum. -/
theorem gevreyFactors_centered_certificate_order {n N D R : ℕ} {K C B η : ℝ}
    (p : MvPolynomial (Fin n) ℝ) (g : Fin N → C(UnitAddTorus (Fin n), ℂ))
    (hn : 1 ≤ n) (hNK : (N : ℝ) ≤ K) (hC : 0 < C) (hB : 0 < B) (hη : 0 ≤ η)
    (hG : ∀ a, HasTorusGevreyBound (g a) η C B) (hD : p.totalDegree ≤ D)
    (hfactor : ∀ y, cosineLift p y - polyMin p = ∑ a, ‖g a y‖ ^ 2)
    (hR : 2 * n * gevreyStartingBandwidth n D B η ≤ R) :
    p - MvPolynomial.C (polyMin p - gevreyRateError n (truncationOrder n R) K C B η) ∈
      BoxPreordering n R := by
  have hdegree : (p - MvPolynomial.C (polyMin p)).totalDegree ≤ D := by
    exact (MvPolynomial.totalDegree_sub_C_le p (polyMin p)).trans hD
  have hidentity : ∀ y,
      cosineLift (p - MvPolynomial.C (polyMin p)) y = ∑ a, ‖g a y‖ ^ 2 := by
    intro y
    simpa only [cosineLift, map_sub, MvPolynomial.eval_C] using hfactor y
  have h := gevreyFactors_certificate_order (p - MvPolynomial.C (polyMin p)) g
    hn hNK hC hB hη hG hdegree hidentity hR
  convert h using 1
  simp only [map_sub]
  ring

/-- A feasible explicit error makes the hierarchy value real and bounds its nonnegative gap. -/
theorem hierarchy_gap_of_certificate {n R : ℕ} (p : MvPolynomial (Fin n) ℝ) {E : ℝ}
    (hcert : p - MvPolynomial.C (polyMin p - E) ∈ BoxPreordering n R) :
    ∃ b : ℝ, lasserre_bound_box_preo p R = (b : WithBot ℝ) ∧
      0 ≤ polyMin p - b ∧ polyMin p - b ≤ E := by
  obtain ⟨b, hb⟩ := QuarticConvergence.exists_real_lasserre_bound_box_preo_of_feasible p R hcert
  have hlower := lasserre_bound_box_preo_ge_feasible p R hcert
  have hupper := lasserre_bound_box_preo_le_polyMin p R
  rw [hb, WithBot.coe_le_coe] at hlower hupper
  exact ⟨b, hb, by linarith, by linarith⟩

/-- Generic hierarchy convergence from a quantitative centered Gevrey factorization. -/
theorem gevreyFactors_hierarchy_rate {n N D R : ℕ} {K C B η : ℝ}
    (p : MvPolynomial (Fin n) ℝ) (g : Fin N → C(UnitAddTorus (Fin n), ℂ))
    (hn : 1 ≤ n) (hNK : (N : ℝ) ≤ K) (hC : 0 < C) (hB : 0 < B) (hη : 0 ≤ η)
    (hG : ∀ a, HasTorusGevreyBound (g a) η C B) (hD : p.totalDegree ≤ D)
    (hfactor : ∀ y, cosineLift p y - polyMin p = ∑ a, ‖g a y‖ ^ 2)
    (hR : 2 * n * gevreyStartingBandwidth n D B η ≤ R) :
    ∃ b : ℝ, lasserre_bound_box_preo p R = (b : WithBot ℝ) ∧
      0 ≤ polyMin p - b ∧
      polyMin p - b ≤ gevreyRateError n (truncationOrder n R) K C B η :=
  hierarchy_gap_of_certificate p
    (gevreyFactors_centered_certificate_order p g hn hNK hC hB hη hG hD hfactor hR)

/-- The requested `1-ξ` hierarchy rate, before supplying the conditioned factor construction. -/
theorem gevreyFactors_hierarchy_rate_xi {n N D R : ℕ} {K C B ξ : ℝ}
    (p : MvPolynomial (Fin n) ℝ) (g : Fin N → C(UnitAddTorus (Fin n), ℂ))
    (hn : 1 ≤ n) (hNK : (N : ℝ) ≤ K) (hC : 0 < C) (hB : 0 < B)
    (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1 / 2)
    (hG : ∀ a, HasTorusGevreyBound (g a) (gevreyExcess ξ) C B) (hD : p.totalDegree ≤ D)
    (hfactor : ∀ y, cosineLift p y - polyMin p = ∑ a, ‖g a y‖ ^ 2)
    (hR : 2 * n * gevreyStartingBandwidth n D B (gevreyExcess ξ) ≤ R) :
    ∃ b : ℝ, lasserre_bound_box_preo p R = (b : WithBot ℝ) ∧
      0 ≤ polyMin p - b ∧
      polyMin p - b ≤ orderError n R (gevreyRateAmplitude n K C B (gevreyExcess ξ))
        (gevreyRateScale B (gevreyExcess ξ)) ξ := by
  simpa only [gevreyRateError, orderError, inv_one_add_gevreyExcess hξ₁] using
    gevreyFactors_hierarchy_rate p g hn hNK hC hB (gevreyExcess_pos hξ₀ hξ₁).le
      hG hD hfactor hR

end OptimalConvergenceRates.StretchedExponentialConvergence
