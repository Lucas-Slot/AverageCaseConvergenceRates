import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Exponent and order conversion for stretched-exponential convergence

The Gevrey parameter corresponding to the requested rate exponent `1 - ξ` is
`ξ / (1 - ξ)`. The hierarchy order is the total degree of a complete weighted SOS
term: bandwidth `s` therefore consumes degree `2 * n * s`.

This file records these exact conversions, their effect on the displayed error bound,
and explicit absorption of polynomial prefactors while retaining half of the decay.
The derivative order is a natural-number floor with a proved admissibility threshold,
replacing the continuous choice in Bach--Rudi, lines 941--943.
-/

namespace OptimalConvergenceRates.StretchedExponentialConvergence

/-- Gevrey excess corresponding to the requested exponent `1 - ξ`. -/
noncomputable def gevreyExcess (ξ : ℝ) : ℝ := ξ / (1 - ξ)

theorem one_sub_exponent_pos {ξ : ℝ} (hξ : ξ ≤ 1 / 2) : 0 < 1 - ξ := by
  linarith

theorem gevreyExcess_pos {ξ : ℝ} (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1 / 2) :
    0 < gevreyExcess ξ :=
  div_pos hξ₀ (one_sub_exponent_pos hξ₁)

theorem gevreyExcess_le_one {ξ : ℝ} (hξ : ξ ≤ 1 / 2) : gevreyExcess ξ ≤ 1 := by
  apply (div_le_iff₀ (one_sub_exponent_pos hξ)).2
  linarith

/-- The optimized Gevrey exponent is `1 - ξ`, correcting the printed `1 + ξ`. -/
theorem inv_one_add_gevreyExcess {ξ : ℝ} (hξ : ξ ≤ 1 / 2) :
    1 / (1 + gevreyExcess ξ) = 1 - ξ := by
  have hden : 1 - ξ ≠ 0 := ne_of_gt (one_sub_exponent_pos hξ)
  unfold gevreyExcess
  field_simp
  ring

theorem gevreyExcess_mem_Ioc {ξ : ℝ} (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1 / 2) :
    gevreyExcess ξ ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨gevreyExcess_pos hξ₀ hξ₁, gevreyExcess_le_one hξ₁⟩

/-- Trigonometric bandwidth allowed by the repository's full total-degree order. -/
def truncationOrder (n R : ℕ) : ℕ := R / (2 * n)

/-- The bandwidth consumes at most the available total-degree order. -/
theorem truncationOrder_degree_le (n R : ℕ) : 2 * n * truncationOrder n R ≤ R :=
  Nat.mul_div_le R (2 * n)

/-- An explicit degree threshold implies the required bandwidth threshold. -/
theorem le_truncationOrder_iff {n R s₀ : ℕ} (hn : 0 < n) :
    s₀ ≤ truncationOrder n R ↔ 2 * n * s₀ ≤ R := by
  unfold truncationOrder
  rw [Nat.le_div_iff_mul_le (by omega : 0 < 2 * n), Nat.mul_comm s₀]

theorem le_truncationOrder {n R s₀ : ℕ} (hn : 0 < n) (hR : 2 * n * s₀ ≤ R) :
    s₀ ≤ truncationOrder n R :=
  (le_truncationOrder_iff hn).2 hR

theorem truncationOrder_pos {n R : ℕ} (hn : 0 < n) (hR : 2 * n ≤ R) :
    0 < truncationOrder n R := by
  have h := le_truncationOrder (s₀ := 1) hn (by simpa using hR)
  omega

/-- The degree requirement for residual repair persists above the order threshold. -/
theorem degree_le_twice_truncationOrder {n R D s₀ : ℕ} (hn : 0 < n)
    (hD : D ≤ 2 * s₀) (hR : 2 * n * s₀ ≤ R) :
    D ≤ 2 * truncationOrder n R := by
  exact hD.trans (Nat.mul_le_mul_left 2 (le_truncationOrder hn hR))

/-- Integer division loses at most a factor of two above the explicit threshold. -/
theorem order_le_four_mul_truncationOrder {n R : ℕ} (hn : 0 < n)
    (hR : 4 * n ≤ R) : R ≤ 4 * n * truncationOrder n R := by
  have hm : R % (2 * n) < 2 * n := Nat.mod_lt R (by omega)
  have heq := Nat.div_add_mod R (2 * n)
  have hs : 1 ≤ R / (2 * n) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 2 * n)).2
    omega
  unfold truncationOrder
  nlinarith

/-- Real-valued floor comparison used to state the convergence rate directly in `R`. -/
theorem truncationOrder_ge_div_four {n R : ℕ} (hn : 0 < n) (hR : 4 * n ≤ R) :
    (R : ℝ) / (4 * (n : ℝ)) ≤ (truncationOrder n R : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * n)).2
  have h := order_le_four_mul_truncationOrder hn hR
  have h' : (R : ℝ) ≤ 4 * (n : ℝ) * (truncationOrder n R : ℝ) := by
    exact_mod_cast h
  nlinarith

/-- Error profile at the canonical integer bandwidth; constants are supplied explicitly. -/
noncomputable def orderError (n R : ℕ) (A L ξ : ℝ) : ℝ :=
  A * Real.exp (-((truncationOrder n R : ℝ) / L) ^ (1 - ξ))

theorem orderError_nonneg (n R : ℕ) {A : ℝ} (hA : 0 ≤ A) (L ξ : ℝ) :
    0 ≤ orderError n R A L ξ :=
  mul_nonneg hA (Real.exp_pos _).le

theorem orderError_pos (n R : ℕ) {A : ℝ} (hA : 0 < A) (L ξ : ℝ) :
    0 < orderError n R A L ξ :=
  mul_pos hA (Real.exp_pos _)

/-- Conversion of the canonical bandwidth rate into the direct-in-order rate. -/
theorem orderError_le_direct {n R : ℕ} {A L ξ : ℝ} (hn : 0 < n)
    (hR : 4 * n ≤ R) (hA : 0 ≤ A) (hL : 0 < L) (hξ : ξ ≤ 1) :
    orderError n R A L ξ ≤
      A * Real.exp (-((R : ℝ) / (4 * (n : ℝ) * L)) ^ (1 - ξ)) := by
  have hbase : (R : ℝ) / (4 * (n : ℝ) * L) ≤
      (truncationOrder n R : ℝ) / L := by
    rw [← div_div]
    exact div_le_div_of_nonneg_right (truncationOrder_ge_div_four hn hR) hL.le
  have hpow := Real.rpow_le_rpow (by positivity) hbase (sub_nonneg.mpr hξ)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hpow)) hA

/-- The exact global maximum bound for a real power times a decaying exponential. -/
theorem rpow_mul_exp_neg_mul_le {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 < b) :
    x ^ a * Real.exp (-b * x) ≤ (a / b) ^ a * Real.exp (-a) := by
  rcases eq_or_lt_of_le ha with ha₀ | ha₀
  · subst a
    simp only [Real.rpow_zero, one_mul, neg_zero, Real.exp_zero]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  have hbase : x ≤ (a / b) * Real.exp (b * x / a - 1) := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b * x / a - 1))
      (div_nonneg ha hb.le)
    have hid : a / b * (b * x / a - 1 + 1) = x := by
      field_simp
      ring
    exact hid.symm.trans_le h
  have hpow := Real.rpow_le_rpow hx hbase ha
  rw [Real.mul_rpow (div_nonneg ha hb.le) (Real.exp_pos _).le, ← Real.exp_mul] at hpow
  have hexponent : (b * x / a - 1) * a = b * x - a := by
    field_simp
  rw [hexponent] at hpow
  calc
    x ^ a * Real.exp (-b * x) ≤
        ((a / b) ^ a * Real.exp (b * x - a)) * Real.exp (-b * x) :=
      mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = (a / b) ^ a * Real.exp (-a) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

/-- Explicit cost of absorbing a power into half a stretched-exponential decay.
For `a = 0` this is `1`, using the convention `Real.rpow_zero`.
-/
noncomputable def polynomialAbsorptionConstant (a b γ : ℝ) : ℝ :=
  (2 * a / (b * γ)) ^ (a / γ)

theorem polynomialAbsorptionConstant_pos {a b γ : ℝ} (ha : 0 ≤ a)
    (hb : 0 < b) (hγ : 0 < γ) : 0 < polynomialAbsorptionConstant a b γ := by
  rcases eq_or_lt_of_le ha with ha₀ | ha₀
  · subst a
    simp [polynomialAbsorptionConstant]
  · exact Real.rpow_pos_of_pos (by positivity) _

/-- A polynomial prefactor costs the displayed explicit constant and half the decay.
This bound holds for every nonnegative `x`, including `x = 0`, and needs no threshold.
-/
theorem polynomial_prefactor_absorption {x a b γ : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a)
    (hb : 0 < b) (hγ : 0 < γ) :
    x ^ a * Real.exp (-b * x ^ γ) ≤
      polynomialAbsorptionConstant a b γ * Real.exp (-(b / 2) * x ^ γ) := by
  have hp : 0 ≤ a / γ := div_nonneg ha hγ.le
  have h := rpow_mul_exp_neg_mul_le (Real.rpow_nonneg hx γ) hp (half_pos hb)
  have hpower : (x ^ γ) ^ (a / γ) = x ^ a := by
    rw [← Real.rpow_mul hx]
    congr 1
    field_simp
  have hconstant : (a / γ) / (b / 2) = 2 * a / (b * γ) := by ring
  rw [hpower, hconstant] at h
  have hexp : Real.exp (-(a / γ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp)
  have hbound : x ^ a * Real.exp (-(b / 2) * x ^ γ) ≤
      polynomialAbsorptionConstant a b γ := by
    refine h.trans ?_
    exact (mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg (by positivity) _)).trans_eq
      (mul_one _)
  calc
    x ^ a * Real.exp (-b * x ^ γ) =
        (x ^ a * Real.exp (-(b / 2) * x ^ γ)) * Real.exp (-(b / 2) * x ^ γ) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ polynomialAbsorptionConstant a b γ * Real.exp (-(b / 2) * x ^ γ) :=
      mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le

/-- Natural polynomial powers are a direct instance of the real-power estimate. -/
theorem polynomial_prefactor_absorption_nat {x b γ : ℝ} (a : ℕ) (hx : 0 ≤ x)
    (hb : 0 < b) (hγ : 0 < γ) :
    x ^ a * Real.exp (-b * x ^ γ) ≤
      polynomialAbsorptionConstant a b γ * Real.exp (-(b / 2) * x ^ γ) := by
  simpa only [Real.rpow_natCast] using
    polynomial_prefactor_absorption hx (Nat.cast_nonneg a) hb hγ

/-- Continuous scale used only to specify the integer derivative order. -/
noncomputable def derivativeScale (s B η : ℝ) : ℝ :=
  (s / (2 * B)) ^ (1 / (1 + η))

/-- Actual derivative order, chosen as a natural number. -/
noncomputable def optimizedDerivativeOrder (s B η : ℝ) : ℕ :=
  ⌊derivativeScale s B η⌋₊

/-- Explicit bandwidth threshold ensuring an admissible derivative order above dimension `n`. -/
noncomputable def derivativeThreshold (n : ℕ) (B η : ℝ) : ℝ :=
  2 * B * (2 * ((n : ℝ) + 1)) ^ (1 + η)

/-- Natural bandwidth threshold obtained by rounding the explicit real threshold upward. -/
noncomputable def derivativeThresholdOrder (n : ℕ) (B η : ℝ) : ℕ :=
  ⌈derivativeThreshold n B η⌉₊

theorem derivativeThreshold_le_of_order {n s : ℕ} {B η : ℝ}
    (hs : derivativeThresholdOrder n B η ≤ s) : derivativeThreshold n B η ≤ (s : ℝ) :=
  (Nat.le_ceil _).trans (Nat.cast_le.mpr hs)

theorem derivativeThreshold_pos (n : ℕ) {B η : ℝ} (hB : 0 < B) :
    0 < derivativeThreshold n B η := by
  unfold derivativeThreshold
  positivity

theorem derivativeScale_nonneg {s B η : ℝ} (hs : 0 ≤ s) (hB : 0 < B) :
    0 ≤ derivativeScale s B η := by
  exact Real.rpow_nonneg (by positivity) _

theorem derivativeScale_rpow {s B η : ℝ} (hs : 0 ≤ s) (hB : 0 < B) (hη : 0 ≤ η) :
    derivativeScale s B η ^ (1 + η) = s / (2 * B) := by
  unfold derivativeScale
  rw [one_div, Real.rpow_inv_rpow (by positivity) (by linarith)]

theorem derivativeScale_ge_of_threshold {n : ℕ} {s B η : ℝ} (hB : 0 < B)
    (hη : 0 ≤ η) (hs : derivativeThreshold n B η ≤ s) :
    2 * ((n : ℝ) + 1) ≤ derivativeScale s B η := by
  have hs₀ : 0 < s := (derivativeThreshold_pos n hB).trans_le hs
  unfold derivativeScale
  rw [one_div]
  apply (Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by linarith)).2
  apply (le_div_iff₀ (by positivity : 0 < 2 * B)).2
  simpa only [derivativeThreshold, mul_comm] using hs

theorem optimizedDerivativeOrder_le_scale {s B η : ℝ} (hs : 0 ≤ s) (hB : 0 < B) :
    (optimizedDerivativeOrder s B η : ℝ) ≤ derivativeScale s B η :=
  Nat.floor_le (derivativeScale_nonneg hs hB)

theorem optimizedDerivativeOrder_ge_half {s B η : ℝ}
    (hz : 2 ≤ derivativeScale s B η) :
    derivativeScale s B η / 2 ≤ (optimizedDerivativeOrder s B η : ℝ) := by
  have h := Nat.lt_floor_add_one (derivativeScale s B η)
  change derivativeScale s B η / 2 ≤ (⌊derivativeScale s B η⌋₊ : ℝ)
  linarith

theorem optimizedDerivativeOrder_admissible {n : ℕ} {s B η : ℝ} (hB : 0 < B)
    (hη : 0 ≤ η) (hs : derivativeThreshold n B η ≤ s) :
    n + 1 ≤ optimizedDerivativeOrder s B η := by
  apply Nat.le_floor
  have h := derivativeScale_ge_of_threshold hB hη hs
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  push_cast
  linarith

/-- At the chosen integer derivative order, the base of the tail bound is at most one half. -/
theorem optimizedDerivativeOrder_base_le_half {s B η : ℝ} (hs : 0 < s)
    (hB : 0 < B) (hη : 0 ≤ η) :
    B / s * (optimizedDerivativeOrder s B η : ℝ) ^ (1 + η) ≤ 1 / 2 := by
  have hpow := Real.rpow_le_rpow (Nat.cast_nonneg _)
    (optimizedDerivativeOrder_le_scale (η := η) hs.le hB) (by linarith : 0 ≤ 1 + η)
  rw [derivativeScale_rpow hs.le hB hη] at hpow
  have h := mul_le_mul_of_nonneg_left hpow (div_nonneg hB.le hs.le)
  have heq : B / s * (s / (2 * B)) = 1 / 2 := by field_simp
  exact h.trans_eq heq

/-- The integer rounding loses at most one half of the exponential decay. -/
theorem optimizedDerivativeOrder_decay {s B η : ℝ} (hs : 0 < s) (hB : 0 < B)
    (hη : 0 ≤ η) (hz : 2 ≤ derivativeScale s B η) :
    (B / s * (optimizedDerivativeOrder s B η : ℝ) ^ (1 + η)) ^
        optimizedDerivativeOrder s B η ≤
      Real.exp (-(Real.log 2) / 2 * derivativeScale s B η) := by
  have hbase := optimizedDerivativeOrder_base_le_half hs hB hη
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hround := optimizedDerivativeOrder_ge_half hz
  calc
    _ ≤ (1 / 2 : ℝ) ^ optimizedDerivativeOrder s B η :=
      pow_le_pow_left₀ (by positivity) hbase _
    _ = Real.exp (-Real.log 2 * (optimizedDerivativeOrder s B η : ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
      congr 1
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
    _ ≤ Real.exp (-(Real.log 2) / 2 * derivativeScale s B η) := by
      apply Real.exp_le_exp.mpr
      nlinarith

/-- The dimension denominator costs at most a factor one at an admissible integer order. -/
theorem derivativeOrder_gap_ge_one {n k : ℕ} (hk : n + 1 ≤ k) :
    1 ≤ (k : ℝ) - n := by
  have h : (n : ℝ) + 1 ≤ k := by exact_mod_cast hk
  linarith

/-- A family of all-order derivative bounds gives an explicit stretched-exponential bound.
The order is chosen by `optimizedDerivativeOrder`, so the hypothesis is used only at a
proved admissible natural number, and the factor `k - n` is retained until that point.
-/
theorem optimize_derivative_bound (n : ℕ) {u C s B η : ℝ} (hC : 0 ≤ C) (hB : 0 < B)
    (hη : 0 ≤ η) (hs : derivativeThreshold n B η ≤ s)
    (hbound : ∀ k : ℕ, n + 1 ≤ k →
      u ≤ C * s ^ n * (B / s) ^ k * (k : ℝ) ^ ((1 + η) * (k : ℝ)) / ((k : ℝ) - n)) :
    u ≤ C * s ^ n * Real.exp (-(Real.log 2) / 2 * derivativeScale s B η) := by
  have hs₀ : 0 < s := (derivativeThreshold_pos n hB).trans_le hs
  have hk := optimizedDerivativeOrder_admissible hB hη hs
  have hz : 2 ≤ derivativeScale s B η := by
    have h := derivativeScale_ge_of_threshold hB hη hs
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hnorm (k : ℕ) : C * s ^ n * (B / s) ^ k * (k : ℝ) ^ ((1 + η) * (k : ℝ)) =
      C * s ^ n * (B / s * (k : ℝ) ^ (1 + η)) ^ k := by
    rw [Real.rpow_mul_natCast (Nat.cast_nonneg _), mul_pow]
    ring
  calc
    u ≤ C * s ^ n * (B / s) ^ optimizedDerivativeOrder s B η *
        (optimizedDerivativeOrder s B η : ℝ) ^
          ((1 + η) * (optimizedDerivativeOrder s B η : ℝ)) /
          ((optimizedDerivativeOrder s B η : ℝ) - n) := hbound _ hk
    _ = (C * s ^ n *
        (B / s * (optimizedDerivativeOrder s B η : ℝ) ^ (1 + η)) ^
          optimizedDerivativeOrder s B η) /
          ((optimizedDerivativeOrder s B η : ℝ) - n) := by rw [hnorm]
    _ ≤ C * s ^ n *
        (B / s * (optimizedDerivativeOrder s B η : ℝ) ^ (1 + η)) ^
          optimizedDerivativeOrder s B η :=
      div_le_self (by positivity) (derivativeOrder_gap_ge_one hk)
    _ ≤ C * s ^ n * Real.exp (-(Real.log 2) / 2 * derivativeScale s B η) :=
      mul_le_mul_of_nonneg_left (optimizedDerivativeOrder_decay hs₀ hB hη hz) (by positivity)

/-- Explicit coefficient of `s ^ (1 / (1 + η))` in the optimized exponential. -/
noncomputable def derivativeDecayRate (B η : ℝ) : ℝ :=
  (Real.log 2 / 2) / (2 * B) ^ (1 / (1 + η))

theorem derivativeDecayRate_pos {B η : ℝ} (hB : 0 < B) :
    0 < derivativeDecayRate B η := by
  unfold derivativeDecayRate
  exact div_pos (half_pos (Real.log_pos (by norm_num))) (Real.rpow_pos_of_pos (by positivity) _)

theorem derivativeDecayRate_mul_rpow {s B η : ℝ} (hs : 0 ≤ s) (hB : 0 < B) :
    -(Real.log 2) / 2 * derivativeScale s B η =
      -derivativeDecayRate B η * s ^ (1 / (1 + η)) := by
  unfold derivativeScale derivativeDecayRate
  rw [Real.div_rpow hs (by positivity)]
  ring

/-- Integer optimization followed by explicit polynomial-prefactor absorption.
Both the constant and the starting threshold are displayed functions of the input parameters.
-/
theorem optimize_derivative_bound_absorbed (n : ℕ) {u C s B η : ℝ}
    (hC : 0 ≤ C) (hB : 0 < B) (hη : 0 ≤ η) (hs : derivativeThreshold n B η ≤ s)
    (hbound : ∀ k : ℕ, n + 1 ≤ k →
      u ≤ C * s ^ n * (B / s) ^ k * (k : ℝ) ^ ((1 + η) * (k : ℝ)) / ((k : ℝ) - n)) :
    u ≤ (C * polynomialAbsorptionConstant n (derivativeDecayRate B η) (1 / (1 + η))) *
      Real.exp (-(derivativeDecayRate B η / 2) * s ^ (1 / (1 + η))) := by
  have hs₀ : 0 < s := (derivativeThreshold_pos n hB).trans_le hs
  have hγ : 0 < 1 / (1 + η) := by positivity
  have hraw := optimize_derivative_bound n hC hB hη hs hbound
  rw [derivativeDecayRate_mul_rpow hs₀.le hB] at hraw
  have habs := polynomial_prefactor_absorption_nat n hs₀.le
    (derivativeDecayRate_pos (η := η) hB) hγ
  calc
    u ≤ C * s ^ n * Real.exp (-derivativeDecayRate B η * s ^ (1 / (1 + η))) := hraw
    _ ≤ C * (polynomialAbsorptionConstant n (derivativeDecayRate B η) (1 / (1 + η)) *
        Real.exp (-(derivativeDecayRate B η / 2) * s ^ (1 / (1 + η)))) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left habs hC
    _ = _ := by ring

end OptimalConvergenceRates.StretchedExponentialConvergence
