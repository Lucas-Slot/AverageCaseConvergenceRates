import OptimalConvergenceRates.AverageCase.UpperBounds.HighOrderProduct
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic

/-!
# Quantitative Gevrey weights and products

The weight `(k!)^(1 + η)` is written as `k! * (k!)^η`. This separates the
factorial absorbed by the Leibniz coefficients from the additional Gevrey growth.
All derivative orders, including zero, use an explicit amplitude.
-/

open Finset
open scoped ContDiff

noncomputable section

namespace OptimalConvergenceRates.StretchedExponentialConvergence

/-- Factorial weight for Gevrey order `1 + η`. -/
def gevreyWeight (η : ℝ) (k : ℕ) : ℝ :=
  (k.factorial : ℝ) * (k.factorial : ℝ) ^ η

@[simp] theorem gevreyWeight_zero (η : ℝ) : gevreyWeight η 0 = 1 := by
  simp [gevreyWeight]

theorem gevreyWeight_pos (η : ℝ) (k : ℕ) : 0 < gevreyWeight η k := by
  unfold gevreyWeight
  positivity

theorem gevreyWeight_eq_rpow (η : ℝ) (k : ℕ) :
    gevreyWeight η k = (k.factorial : ℝ) ^ (1 + η) := by
  rw [Real.rpow_add (by positivity), Real.rpow_one]
  rfl

/-- Exact ratio of consecutive Gevrey weights. -/
theorem gevreyWeight_succ_eq (η : ℝ) (k : ℕ) :
    gevreyWeight η (k + 1) = ((k : ℝ) + 1) ^ (1 + η) * gevreyWeight η k := by
  rw [gevreyWeight_eq_rpow, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Real.mul_rpow (by positivity) (by positivity), gevreyWeight_eq_rpow]

/-- The factorial part absorbs the number of terms in an order-`k` Leibniz sum. -/
theorem succ_mul_gevreyWeight_le {η : ℝ} (hη : 0 ≤ η) (k : ℕ) :
    ((k : ℝ) + 1) * gevreyWeight η k ≤ gevreyWeight η (k + 1) := by
  rw [gevreyWeight_succ_eq, Real.rpow_add (by positivity), Real.rpow_one]
  have hpow : 1 ≤ ((k : ℝ) + 1) ^ η :=
    Real.one_le_rpow (le_add_of_nonneg_left (Nat.cast_nonneg k)) hη
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity))
      (gevreyWeight_pos η k).le

/-- Shifting a derivative costs an explicit exponential factor in its base. -/
theorem gevreyWeight_succ_le {η : ℝ} (hη : 0 ≤ η) (k : ℕ) :
    gevreyWeight η (k + 1) ≤ ((2 : ℝ) ^ (1 + η)) ^ k * gevreyWeight η k := by
  rw [gevreyWeight_succ_eq]
  apply mul_le_mul_of_nonneg_right _ (gevreyWeight_pos η k).le
  have hk : (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := k))
  have h := Real.rpow_le_rpow (by positivity) hk (by positivity : 0 ≤ 1 + η)
  have heq : ((2 : ℝ) ^ k) ^ (1 + η) = ((2 : ℝ) ^ (1 + η)) ^ k := by
    rw [← Real.rpow_natCast_mul (by norm_num), mul_comm,
      Real.rpow_mul_natCast (by norm_num)]
  exact h.trans_eq heq

/-- The factorial Gevrey weight has the growth used in Fourier-tail optimization. -/
theorem gevreyWeight_le_order_rpow {η : ℝ} (hη : 0 ≤ η) (k : ℕ) :
    gevreyWeight η k ≤ (k : ℝ) ^ ((1 + η) * (k : ℝ)) := by
  have hfactorial : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by
    exact_mod_cast Nat.factorial_le_pow k
  calc
    gevreyWeight η k = (k.factorial : ℝ) ^ (1 + η) := gevreyWeight_eq_rpow η k
    _ ≤ ((k : ℝ) ^ k) ^ (1 + η) :=
      Real.rpow_le_rpow (by positivity) hfactorial (by positivity)
    _ = (k : ℝ) ^ ((1 + η) * (k : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1
      ring

/-- Converting the paper's power weight to a factorial weight costs an explicit exponential base. -/
theorem order_rpow_le_exp_mul_factorial_rpow {η : ℝ} (hη : 0 ≤ η) (k : ℕ) :
    (k : ℝ) ^ ((k : ℝ) * η) ≤ Real.exp ((k : ℝ) * η) * (k.factorial : ℝ) ^ η := by
  have hfactorial : (k : ℝ) ^ k ≤ Real.exp k * (k.factorial : ℝ) :=
    (div_le_iff₀ (by positivity)).mp (Real.pow_div_factorial_le_exp k (Nat.cast_nonneg k) k)
  have h := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ k) hfactorial hη
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg k),
    Real.mul_rpow (Real.exp_pos _).le (by positivity), ← Real.exp_mul] at h
  exact h

/-- The binomial coefficient costs no extra factorial in a Gevrey product. -/
theorem choose_mul_gevreyWeight_mul_le {η : ℝ} (hη : 0 ≤ η) {k i : ℕ}
    (hi : i ≤ k) :
    (k.choose i : ℝ) * gevreyWeight η i * gevreyWeight η (k - i) ≤
      gevreyWeight η k := by
  have hfactor : (k.choose i : ℝ) * (i.factorial : ℝ) * ((k - i).factorial : ℝ) =
      (k.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  have hproduct : (i.factorial : ℝ) * ((k - i).factorial : ℝ) ≤
      (k.factorial : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos k)
      (Nat.factorial_mul_factorial_dvd_factorial hi)
  unfold gevreyWeight
  calc
    (k.choose i : ℝ) * ((i.factorial : ℝ) * (i.factorial : ℝ) ^ η) *
        (((k - i).factorial : ℝ) * ((k - i).factorial : ℝ) ^ η) =
        ((k.choose i : ℝ) * (i.factorial : ℝ) * ((k - i).factorial : ℝ)) *
          ((i.factorial : ℝ) ^ η * ((k - i).factorial : ℝ) ^ η) := by ring
    _ = (k.factorial : ℝ) *
        ((i.factorial : ℝ) * ((k - i).factorial : ℝ)) ^ η := by
      rw [hfactor, Real.mul_rpow (by positivity) (by positivity)]
    _ ≤ (k.factorial : ℝ) * (k.factorial : ℝ) ^ η :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hproduct hη)
        (by positivity)

/-- Summing the Leibniz terms introduces only an exponential loss in the base. -/
theorem sum_choose_mul_gevreyWeight_le {η : ℝ} (hη : 0 ≤ η) (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * gevreyWeight η i * gevreyWeight η (k - i)) ≤
        (2 : ℝ) ^ k * gevreyWeight η k := by
  calc
    _ ≤ ∑ _i ∈ Finset.range (k + 1), gevreyWeight η k := by
      apply Finset.sum_le_sum
      intro i hi
      exact choose_mul_gevreyWeight_mul_le hη (Finset.mem_range_succ_iff.mp hi)
    _ = ((k : ℝ) + 1) * gevreyWeight η k := by simp
    _ ≤ (2 : ℝ) ^ k * gevreyWeight η k := by
      apply mul_le_mul_of_nonneg_right _ (gevreyWeight_pos η k).le
      exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := k))

/-- A local all-order derivative estimate with explicit Gevrey amplitude and base. -/
structure HasGevreyBoundAt {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (η C B : ℝ) : Prop where
  smooth : ContDiffAt ℝ ∞ f x
  bound : ∀ k : ℕ, ‖iteratedFDeriv ℝ k f x‖ ≤ C * B ^ k * gevreyWeight η k

/-- Increasing a nonnegative derivative base preserves the same Gevrey estimate. -/
theorem HasGevreyBoundAt.mono_base {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    {η C B B' : ℝ} (hf : HasGevreyBoundAt f x η C B) (hC : 0 ≤ C)
    (hB : 0 ≤ B) (hBB' : B ≤ B') : HasGevreyBoundAt f x η C B' := by
  refine ⟨hf.smooth, fun k ↦ (hf.bound k).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB hBB' k) hC)
    (gevreyWeight_pos η k).le

/-- Increasing a nonnegative amplitude preserves the Gevrey estimate. -/
theorem HasGevreyBoundAt.mono_amplitude {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} {η C C' B : ℝ} (hf : HasGevreyBoundAt f x η C B)
    (hCC' : C ≤ C') (hB : 0 ≤ B) : HasGevreyBoundAt f x η C' B := by
  refine ⟨hf.smooth, fun k ↦ (hf.bound k).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hCC' (pow_nonneg hB k)) (gevreyWeight_pos η k).le

/-- Product closure preserves the Gevrey order and doubles only the derivative base. -/
theorem HasGevreyBoundAt.mul {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    {η Cf Cg B : ℝ} (hf : HasGevreyBoundAt f x η Cf B)
    (hg : HasGevreyBoundAt g x η Cg B) (hη : 0 ≤ η) (hCf : 0 ≤ Cf)
    (hCg : 0 ≤ Cg) (hB : 0 ≤ B) :
    HasGevreyBoundAt (fun y ↦ f y * g y) x η (Cf * Cg) (2 * B) := by
  refine ⟨hf.smooth.mul hg.smooth, fun k ↦ ?_⟩
  have hterm (i : ℕ) (hi : i ∈ Finset.range (k + 1)) :
      (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ *
          ‖iteratedFDeriv ℝ (k - i) g x‖ ≤
        Cf * Cg * B ^ k *
          ((k.choose i : ℝ) * gevreyWeight η i * gevreyWeight η (k - i)) := by
    have hi_le := Finset.mem_range_succ_iff.mp hi
    have hwi := (gevreyWeight_pos η i).le
    have hwj := (gevreyWeight_pos η (k - i)).le
    calc
      _ ≤ (k.choose i : ℝ) * (Cf * B ^ i * gevreyWeight η i) *
          (Cg * B ^ (k - i) * gevreyWeight η (k - i)) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left (hf.bound i) (by positivity)
        · exact hg.bound (k - i)
        · exact norm_nonneg _
        · positivity
      _ = Cf * Cg * (B ^ i * B ^ (k - i)) *
          ((k.choose i : ℝ) * gevreyWeight η i * gevreyWeight η (k - i)) := by ring
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le hi_le]
  calc
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (k - i) g x‖ :=
      AverageCase.UpperBounds.norm_iteratedFDeriv_mul_le_of_contDiffAt_order
        (hf.smooth.of_le (by simp)) (hg.smooth.of_le (by simp))
    _ ≤ ∑ i ∈ Finset.range (k + 1), Cf * Cg * B ^ k *
        ((k.choose i : ℝ) * gevreyWeight η i * gevreyWeight η (k - i)) :=
      Finset.sum_le_sum hterm
    _ = Cf * Cg * B ^ k * (∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * gevreyWeight η i * gevreyWeight η (k - i)) := by
      rw [Finset.mul_sum]
    _ ≤ Cf * Cg * B ^ k * ((2 : ℝ) ^ k * gevreyWeight η k) :=
      mul_le_mul_of_nonneg_left (sum_choose_mul_gevreyWeight_le hη k) (by positivity)
    _ = (Cf * Cg) * (2 * B) ^ k * gevreyWeight η k := by rw [mul_pow]; ring

/-- Product estimates with different bases use twice their maximum. -/
theorem HasGevreyBoundAt.mul_max {n : ℕ} {f g : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} {η Cf Cg Bf Bg : ℝ} (hf : HasGevreyBoundAt f x η Cf Bf)
    (hg : HasGevreyBoundAt g x η Cg Bg) (hη : 0 ≤ η) (hCf : 0 ≤ Cf)
    (hCg : 0 ≤ Cg) (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg) :
    HasGevreyBoundAt (fun y ↦ f y * g y) x η (Cf * Cg) (2 * max Bf Bg) :=
  (hf.mono_base hCf hBf (le_max_left Bf Bg)).mul
    (hg.mono_base hCg hBg (le_max_right Bf Bg)) hη hCf hCg
    (hBf.trans (le_max_left Bf Bg))

end OptimalConvergenceRates.StretchedExponentialConvergence
