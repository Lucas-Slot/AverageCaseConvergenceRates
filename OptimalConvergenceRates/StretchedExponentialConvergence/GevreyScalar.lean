import OptimalConvergenceRates.StretchedExponentialConvergence.GevreyCalculus
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Algebra.Ring.GeomSum

/-!
# Scalar Gevrey estimates and inversion

Inversion uses the differentiated identity `f⁻¹ * f = 1` and a telescoping geometric
sum. The derivative base is explicit and does not introduce an additional factorial.
-/

open Finset
open scoped ContDiff Topology

noncomputable section

namespace OptimalConvergenceRates.StretchedExponentialConvergence

/-- Scalar all-order Gevrey bounds, including a separate order-zero amplitude. -/
structure HasGevreyDerivBoundAt (f : ℝ → ℝ) (x η C B : ℝ) : Prop where
  smooth : ContDiffAt ℝ ∞ f x
  bound : ∀ k : ℕ, |iteratedDeriv k f x| ≤ C * B ^ k * gevreyWeight η k

/-- Local equality transports the smoothness and every derivative estimate. -/
theorem HasGevreyDerivBoundAt.congr_of_eventuallyEq {f g : ℝ → ℝ} {x η C B : ℝ}
    (hf : HasGevreyDerivBoundAt f x η C B) (hgf : g =ᶠ[𝓝 x] f) :
    HasGevreyDerivBoundAt g x η C B := by
  refine ⟨hf.smooth.congr_of_eventuallyEq hgf, fun k ↦ ?_⟩
  rw [hgf.iteratedDeriv_eq k]
  exact hf.bound k

theorem HasGevreyDerivBoundAt.mono_base {f : ℝ → ℝ} {x η C B B' : ℝ}
    (hf : HasGevreyDerivBoundAt f x η C B) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hBB' : B ≤ B') : HasGevreyDerivBoundAt f x η C B' := by
  refine ⟨hf.smooth, fun k ↦ (hf.bound k).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB hBB' k) hC)
    (gevreyWeight_pos η k).le

theorem HasGevreyDerivBoundAt.mono_amplitude {f : ℝ → ℝ} {x η C C' B : ℝ}
    (hf : HasGevreyDerivBoundAt f x η C B) (hCC' : C ≤ C') (hB : 0 ≤ B) :
    HasGevreyDerivBoundAt f x η C' B := by
  refine ⟨hf.smooth, fun k ↦ (hf.bound k).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC' (pow_nonneg hB k))
    (gevreyWeight_pos η k).le

theorem HasGevreyDerivBoundAt.const (a x η B : ℝ) (hB : 0 ≤ B) :
    HasGevreyDerivBoundAt (fun _ ↦ a) x η |a| B := by
  refine ⟨contDiffAt_const, fun k ↦ ?_⟩
  cases k with
  | zero => simp
  | succ k =>
      simp only [iteratedDeriv_const, Nat.succ_ne_zero, ↓reduceIte, abs_zero]
      exact mul_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg hB _))
        (gevreyWeight_pos η _).le

theorem HasGevreyDerivBoundAt.neg {f : ℝ → ℝ} {x η C B : ℝ}
    (hf : HasGevreyDerivBoundAt f x η C B) :
    HasGevreyDerivBoundAt (fun y ↦ -f y) x η C B := by
  refine ⟨hf.smooth.neg, fun k ↦ ?_⟩
  simpa only [iteratedDeriv_fun_neg, abs_neg] using hf.bound k

theorem HasGevreyDerivBoundAt.const_mul {f : ℝ → ℝ} {x η C B : ℝ}
    (hf : HasGevreyDerivBoundAt f x η C B) (a : ℝ) :
    HasGevreyDerivBoundAt (fun y ↦ a * f y) x η (|a| * C) B := by
  refine ⟨contDiffAt_const.mul hf.smooth, fun k ↦ ?_⟩
  rw [iteratedDeriv_const_mul a (hf.smooth.of_le (by simp)), abs_mul]
  calc
    |a| * |iteratedDeriv k f x| ≤ |a| * (C * B ^ k * gevreyWeight η k) :=
      mul_le_mul_of_nonneg_left (hf.bound k) (abs_nonneg _)
    _ = _ := by ring

theorem HasGevreyDerivBoundAt.add {f g : ℝ → ℝ} {x η Cf Cg B : ℝ}
    (hf : HasGevreyDerivBoundAt f x η Cf B)
    (hg : HasGevreyDerivBoundAt g x η Cg B) :
    HasGevreyDerivBoundAt (fun y ↦ f y + g y) x η (Cf + Cg) B := by
  refine ⟨hf.smooth.add hg.smooth, fun k ↦ ?_⟩
  rw [iteratedDeriv_fun_add (n := k) (hf.smooth.of_le (by simp))
    (hg.smooth.of_le (by simp))]
  calc
    |iteratedDeriv k f x + iteratedDeriv k g x|
        ≤ |iteratedDeriv k f x| + |iteratedDeriv k g x| := abs_add_le _ _
    _ ≤ Cf * B ^ k * gevreyWeight η k + Cg * B ^ k * gevreyWeight η k :=
      add_le_add (hf.bound k) (hg.bound k)
    _ = _ := by ring

theorem HasGevreyDerivBoundAt.add_max {f g : ℝ → ℝ} {x η Cf Cg Bf Bg : ℝ}
    (hf : HasGevreyDerivBoundAt f x η Cf Bf)
    (hg : HasGevreyDerivBoundAt g x η Cg Bg) (hCf : 0 ≤ Cf) (hCg : 0 ≤ Cg)
    (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg) :
    HasGevreyDerivBoundAt (fun y ↦ f y + g y) x η (Cf + Cg) (max Bf Bg) :=
  (hf.mono_base hCf hBf (le_max_left Bf Bg)).add
    (hg.mono_base hCg hBg (le_max_right Bf Bg))

theorem HasGevreyDerivBoundAt.mul {f g : ℝ → ℝ} {x η Cf Cg B : ℝ}
    (hf : HasGevreyDerivBoundAt f x η Cf B)
    (hg : HasGevreyDerivBoundAt g x η Cg B) (hη : 0 ≤ η) (hCf : 0 ≤ Cf)
    (hCg : 0 ≤ Cg) (hB : 0 ≤ B) :
    HasGevreyDerivBoundAt (fun y ↦ f y * g y) x η (Cf * Cg) (2 * B) := by
  refine ⟨hf.smooth.mul hg.smooth, fun k ↦ ?_⟩
  have hterm (j : ℕ) (hj : j ∈ range (k + 1)) :
      (k.choose j : ℝ) * |iteratedDeriv j f x| * |iteratedDeriv (k - j) g x| ≤
        Cf * Cg * B ^ k * ((k.choose j : ℝ) * gevreyWeight η j * gevreyWeight η (k - j)) := by
    have hj' : j ≤ k := mem_range_succ_iff.mp hj
    have hwj := (gevreyWeight_pos η j).le
    calc
      _ ≤ (k.choose j : ℝ) * (Cf * B ^ j * gevreyWeight η j) *
          (Cg * B ^ (k - j) * gevreyWeight η (k - j)) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left (hf.bound j) (by positivity)
        · exact hg.bound (k - j)
        · exact abs_nonneg _
        · positivity
      _ = Cf * Cg * (B ^ j * B ^ (k - j)) *
          ((k.choose j : ℝ) * gevreyWeight η j * gevreyWeight η (k - j)) := by ring
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le hj']
  rw [iteratedDeriv_fun_mul (n := k) (hf.smooth.of_le (by simp))
    (hg.smooth.of_le (by simp))]
  calc
    _ ≤ ∑ j ∈ range (k + 1), (k.choose j : ℝ) *
        |iteratedDeriv j f x| * |iteratedDeriv (k - j) g x| := by
      simpa [abs_mul] using Finset.abs_sum_le_sum_abs
        (fun j ↦ (k.choose j : ℝ) * iteratedDeriv j f x * iteratedDeriv (k - j) g x)
        (range (k + 1))
    _ ≤ ∑ j ∈ range (k + 1), Cf * Cg * B ^ k *
        ((k.choose j : ℝ) * gevreyWeight η j * gevreyWeight η (k - j)) := sum_le_sum hterm
    _ = Cf * Cg * B ^ k * (∑ j ∈ range (k + 1),
        (k.choose j : ℝ) * gevreyWeight η j * gevreyWeight η (k - j)) := by rw [mul_sum]
    _ ≤ Cf * Cg * B ^ k * ((2 : ℝ) ^ k * gevreyWeight η k) :=
      mul_le_mul_of_nonneg_left (sum_choose_mul_gevreyWeight_le hη k) (by positivity)
    _ = (Cf * Cg) * (2 * B) ^ k * gevreyWeight η k := by rw [mul_pow]; ring

theorem HasGevreyDerivBoundAt.mul_max {f g : ℝ → ℝ} {x η Cf Cg Bf Bg : ℝ}
    (hf : HasGevreyDerivBoundAt f x η Cf Bf)
    (hg : HasGevreyDerivBoundAt g x η Cg Bg) (hη : 0 ≤ η) (hCf : 0 ≤ Cf)
    (hCg : 0 ≤ Cg) (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg) :
    HasGevreyDerivBoundAt (fun y ↦ f y * g y) x η (Cf * Cg) (2 * max Bf Bg) :=
  (hf.mono_base hCf hBf (le_max_left Bf Bg)).mul
    (hg.mono_base hCg hBg (le_max_right Bf Bg)) hη hCf hCg
    (hBf.trans (le_max_left Bf Bg))

/-- The Leibniz recurrence determining the derivatives of a reciprocal. -/
theorem iteratedDeriv_inv_succ_mul {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ ∞ f x) (hx : f x ≠ 0) (k : ℕ) :
    iteratedDeriv (k + 1) (fun y ↦ (f y)⁻¹) x * f x =
      -(∑ j ∈ range (k + 1), ((k + 1).choose j : ℝ) *
        iteratedDeriv j (fun y ↦ (f y)⁻¹) x * iteratedDeriv (k + 1 - j) f x) := by
  have heq : (fun y ↦ (f y)⁻¹ * f y) =ᶠ[𝓝 x] (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [hf.continuousAt.eventually_ne hx] with y hy
    exact inv_mul_cancel₀ hy
  have hd := heq.iteratedDeriv_eq (k + 1)
  rw [iteratedDeriv_fun_mul (n := k + 1)
    (f := fun y ↦ (f y)⁻¹) ((hf.inv hx).of_le (by simp)) (hf.of_le (by simp)),
    sum_range_succ] at hd
  simp only [iteratedDeriv_const, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
    ↓reduceIte, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
    iteratedDeriv_zero] at hd
  linarith

theorem abs_iteratedDeriv_inv_succ_mul_le {f : ℝ → ℝ} {x c : ℝ}
    (hf : ContDiffAt ℝ ∞ f x) (hc : 0 < c) (hcx : c ≤ f x) (k : ℕ) :
    c * |iteratedDeriv (k + 1) (fun y ↦ (f y)⁻¹) x| ≤
      ∑ j ∈ range (k + 1), ((k + 1).choose j : ℝ) *
        |iteratedDeriv j (fun y ↦ (f y)⁻¹) x| * |iteratedDeriv (k + 1 - j) f x| := by
  have hx : 0 < f x := hc.trans_le hcx
  calc
    c * |iteratedDeriv (k + 1) (fun y ↦ (f y)⁻¹) x|
        ≤ |iteratedDeriv (k + 1) (fun y ↦ (f y)⁻¹) x| * f x := by
      nlinarith [abs_nonneg (iteratedDeriv (k + 1) (fun y ↦ (f y)⁻¹) x)]
    _ = |iteratedDeriv (k + 1) (fun y ↦ (f y)⁻¹) x * f x| := by
      rw [abs_mul, abs_of_pos hx]
    _ = |∑ j ∈ range (k + 1), ((k + 1).choose j : ℝ) *
        iteratedDeriv j (fun y ↦ (f y)⁻¹) x * iteratedDeriv (k + 1 - j) f x| := by
      rw [iteratedDeriv_inv_succ_mul hf hx.ne', abs_neg]
    _ ≤ _ := by
      simpa [abs_mul] using Finset.abs_sum_le_sum_abs
        (fun j ↦ ((k + 1).choose j : ℝ) *
          iteratedDeriv j (fun y ↦ (f y)⁻¹) x * iteratedDeriv (k + 1 - j) f x)
        (range (k + 1))

/-- The scalar convolution estimate used to close the reciprocal recurrence. -/
theorem inverse_geometric_sum_le {B t : ℝ} (hB : 0 ≤ B) (k : ℕ) :
    t * (∑ j ∈ range (k + 1), B ^ (k + 1 - j) * (B * (1 + t)) ^ j) ≤
      (B * (1 + t)) ^ (k + 1) := by
  have hsum : (∑ j ∈ range (k + 1), B ^ (k + 1 - j) * (B * (1 + t)) ^ j) =
      B * ∑ j ∈ range (k + 1), (B * (1 + t)) ^ j * B ^ (k - j) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    have hj' : j ≤ k := mem_range_succ_iff.mp hj
    rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ]
    ring
  rw [hsum]
  calc
    t * (B * ∑ j ∈ range (k + 1), (B * (1 + t)) ^ j * B ^ (k - j)) =
        (∑ j ∈ range (k + 1), (B * (1 + t)) ^ j * B ^ (k - j)) *
          (B * (1 + t) - B) := by ring
    _ = (B * (1 + t)) ^ (k + 1) - B ^ (k + 1) := by
      simpa only [Nat.add_sub_cancel] using geom_sum₂_mul (B * (1 + t)) B (k + 1)
    _ ≤ _ := sub_le_self _ (pow_nonneg hB _)

/-- Reciprocal closure with amplitude `1/c` and base `B * (1 + C/c)`. -/
theorem HasGevreyDerivBoundAt.inv {f : ℝ → ℝ} {x η C B c : ℝ}
    (hf : HasGevreyDerivBoundAt f x η C B) (hη : 0 ≤ η) (hC : 0 ≤ C)
    (hB : 0 ≤ B) (hc : 0 < c) (hcx : c ≤ f x) :
    HasGevreyDerivBoundAt (fun y ↦ (f y)⁻¹) x η c⁻¹ (B * (1 + C / c)) := by
  have hx : 0 < f x := hc.trans_le hcx
  have hbase : 0 ≤ B * (1 + C / c) := by positivity
  refine ⟨hf.smooth.inv hx.ne', ?_⟩
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      cases k with
      | zero =>
          simpa only [iteratedDeriv_zero, pow_zero, mul_one, gevreyWeight_zero,
            abs_inv, abs_of_pos hx] using inv_anti₀ hc hcx
      | succ k =>
          have hterm (j : ℕ) (hj : j ∈ range (k + 1)) :
              ((k + 1).choose j : ℝ) * |iteratedDeriv j (fun y ↦ (f y)⁻¹) x| *
                |iteratedDeriv (k + 1 - j) f x| ≤
              (C / c) * (B ^ (k + 1 - j) * (B * (1 + C / c)) ^ j) *
                gevreyWeight η (k + 1) := by
            have hj' : j < k + 1 := mem_range.mp hj
            have hgi := ih j hj'
            have hfi := hf.bound (k + 1 - j)
            have hwj := (gevreyWeight_pos η j).le
            calc
              _ ≤ ((k + 1).choose j : ℝ) *
                  (c⁻¹ * (B * (1 + C / c)) ^ j * gevreyWeight η j) *
                  (C * B ^ (k + 1 - j) * gevreyWeight η (k + 1 - j)) := by
                apply mul_le_mul
                · exact mul_le_mul_of_nonneg_left hgi (by positivity)
                · exact hfi
                · exact abs_nonneg _
                · positivity
              _ = (C / c) * (B ^ (k + 1 - j) * (B * (1 + C / c)) ^ j) *
                  (((k + 1).choose j : ℝ) * gevreyWeight η j *
                    gevreyWeight η (k + 1 - j)) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left
                (choose_mul_gevreyWeight_mul_le hη hj'.le) (by positivity)
          apply (mul_le_mul_iff_right₀ hc).1
          calc
            c * |iteratedDeriv (k + 1) (fun y ↦ (f y)⁻¹) x|
                ≤ ∑ j ∈ range (k + 1), ((k + 1).choose j : ℝ) *
                  |iteratedDeriv j (fun y ↦ (f y)⁻¹) x| *
                    |iteratedDeriv (k + 1 - j) f x| := by
              exact abs_iteratedDeriv_inv_succ_mul_le hf.smooth hc hcx k
            _ ≤ ∑ j ∈ range (k + 1), (C / c) *
                (B ^ (k + 1 - j) * (B * (1 + C / c)) ^ j) *
                  gevreyWeight η (k + 1) := sum_le_sum hterm
            _ = ((C / c) * ∑ j ∈ range (k + 1),
                  B ^ (k + 1 - j) * (B * (1 + C / c)) ^ j) *
                    gevreyWeight η (k + 1) := by simp only [sum_mul, mul_sum]
            _ ≤ (B * (1 + C / c)) ^ (k + 1) * gevreyWeight η (k + 1) :=
              mul_le_mul_of_nonneg_right (inverse_geometric_sum_le hB k)
                (gevreyWeight_pos η (k + 1)).le
            _ = c * (c⁻¹ * (B * (1 + C / c)) ^ (k + 1) * gevreyWeight η (k + 1)) := by
              field_simp

/-- Explicit quotient closure for normalizing a positive Gevrey denominator. -/
theorem HasGevreyDerivBoundAt.div {f g : ℝ → ℝ} {x η Cf Cg Bf Bg c : ℝ}
    (hf : HasGevreyDerivBoundAt f x η Cf Bf)
    (hg : HasGevreyDerivBoundAt g x η Cg Bg) (hη : 0 ≤ η) (hCf : 0 ≤ Cf)
    (hCg : 0 ≤ Cg) (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg) (hc : 0 < c) (hcx : c ≤ g x) :
    HasGevreyDerivBoundAt (fun y ↦ f y / g y) x η (Cf * c⁻¹)
      (2 * max Bf (Bg * (1 + Cg / c))) := by
  simpa only [div_eq_mul_inv] using hf.mul_max (hg.inv hη hCg hBg hc hcx)
    hη hCf (inv_nonneg.mpr hc.le) hBf (by positivity)

/-- A first-order linear ODE preserves Gevrey order with an explicit derivative base. -/
theorem hasGevreyDerivBoundAt_of_linear_ode {h a : ℝ → ℝ} {x η Ch Ca Ba : ℝ}
    (hh : ContDiffAt ℝ ∞ h x) (ha : HasGevreyDerivBoundAt a x η Ca Ba)
    (hode : deriv h =ᶠ[𝓝 x] (fun y ↦ a y * h y)) (hzero : |h x| ≤ Ch)
    (hη : 0 ≤ η) (hCh : 0 ≤ Ch) (hCa : 0 ≤ Ca) (hBa : 0 ≤ Ba) :
    HasGevreyDerivBoundAt h x η Ch (max Ca Ba) := by
  have hD : 0 ≤ max Ca Ba := hCa.trans (le_max_left _ _)
  have ha' := ha.mono_base hCa hBa (le_max_right Ca Ba)
  refine ⟨hh, ?_⟩
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      cases k with
      | zero => simpa using hzero
      | succ k =>
          have hterm (j : ℕ) (hj : j ∈ range (k + 1)) :
              (k.choose j : ℝ) * |iteratedDeriv j a x| * |iteratedDeriv (k - j) h x| ≤
                Ca * Ch * (max Ca Ba) ^ k * gevreyWeight η k := by
            have hj' : j ≤ k := mem_range_succ_iff.mp hj
            have hhj := ih (k - j) (by omega)
            have hwj := (gevreyWeight_pos η j).le
            calc
              _ ≤ (k.choose j : ℝ) * (Ca * (max Ca Ba) ^ j * gevreyWeight η j) *
                  (Ch * (max Ca Ba) ^ (k - j) * gevreyWeight η (k - j)) := by
                apply mul_le_mul
                · exact mul_le_mul_of_nonneg_left (ha'.bound j) (by positivity)
                · exact hhj
                · exact abs_nonneg _
                · positivity
              _ = Ca * Ch * ((max Ca Ba) ^ j * (max Ca Ba) ^ (k - j)) *
                  ((k.choose j : ℝ) * gevreyWeight η j * gevreyWeight η (k - j)) := by ring
              _ ≤ Ca * Ch * ((max Ca Ba) ^ j * (max Ca Ba) ^ (k - j)) *
                  gevreyWeight η k := mul_le_mul_of_nonneg_left
                    (choose_mul_gevreyWeight_mul_le hη hj') (by positivity)
              _ = _ := by rw [← pow_add, Nat.add_sub_of_le hj']
          rw [iteratedDeriv_succ', hode.iteratedDeriv_eq k,
            iteratedDeriv_fun_mul (n := k) (ha.smooth.of_le (by simp)) (hh.of_le (by simp))]
          calc
            _ ≤ ∑ j ∈ range (k + 1), (k.choose j : ℝ) *
                |iteratedDeriv j a x| * |iteratedDeriv (k - j) h x| := by
              simpa [abs_mul] using Finset.abs_sum_le_sum_abs
                (fun j ↦ (k.choose j : ℝ) * iteratedDeriv j a x * iteratedDeriv (k - j) h x)
                (range (k + 1))
            _ ≤ ∑ _j ∈ range (k + 1), Ca * Ch * (max Ca Ba) ^ k * gevreyWeight η k :=
              sum_le_sum hterm
            _ = Ch * (max Ca Ba) ^ k * Ca * (((k : ℝ) + 1) * gevreyWeight η k) := by
              simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
              ring
            _ ≤ Ch * (max Ca Ba) ^ k * (max Ca Ba) * gevreyWeight η (k + 1) := by
              apply mul_le_mul
              · exact mul_le_mul_of_nonneg_left (le_max_left Ca Ba) (by positivity)
              · exact succ_mul_gevreyWeight_le hη k
              · exact mul_nonneg (by positivity) (gevreyWeight_pos η k).le
              · positivity
            _ = Ch * (max Ca Ba) ^ (k + 1) * gevreyWeight η (k + 1) := by
              rw [pow_succ]
              ring

/-- Differentiation preserves the Gevrey order at an explicit exponential base cost. -/
theorem HasGevreyDerivBoundAt.deriv {f : ℝ → ℝ} {x η C B : ℝ}
    (hf : HasGevreyDerivBoundAt f x η C B) (hη : 0 ≤ η) (hC : 0 ≤ C) (hB : 0 ≤ B) :
    HasGevreyDerivBoundAt (deriv f) x η (C * B) ((2 : ℝ) ^ (1 + η) * B) := by
  refine ⟨hf.smooth.derivWithin (by simp), fun k ↦ ?_⟩
  rw [← iteratedDeriv_succ']
  calc
    |iteratedDeriv (k + 1) f x| ≤ C * B ^ (k + 1) * gevreyWeight η (k + 1) :=
      hf.bound (k + 1)
    _ ≤ C * B ^ (k + 1) * (((2 : ℝ) ^ (1 + η)) ^ k * gevreyWeight η k) :=
      mul_le_mul_of_nonneg_left (gevreyWeight_succ_le hη k) (by positivity)
    _ = (C * B) * ((2 : ℝ) ^ (1 + η) * B) ^ k * gevreyWeight η k := by
      rw [mul_pow, pow_succ]
      ring

/-- The explicit derivative base for a positive square root. -/
def sqrtGevreyBase (η C B c : ℝ) : ℝ :=
  max (C * B / (2 * c))
    (2 * max ((2 : ℝ) ^ (1 + η) * B) (B * (1 + C / c)))

/-- Positive square roots preserve Gevrey order; their amplitude is the upper bound `sqrt C`. -/
theorem HasGevreyDerivBoundAt.sqrt {f : ℝ → ℝ} {x η C B c : ℝ}
    (hf : HasGevreyDerivBoundAt f x η C B) (hη : 0 ≤ η) (hC : 0 ≤ C)
    (hB : 0 ≤ B) (hc : 0 < c) (hcx : c ≤ f x) :
    HasGevreyDerivBoundAt (fun y ↦ Real.sqrt (f y)) x η (Real.sqrt C)
      (sqrtGevreyBase η C B c) := by
  have hx : 0 < f x := hc.trans_le hcx
  let a : ℝ → ℝ := fun y ↦ ((1 / 2) * _root_.deriv f y) * (f y)⁻¹
  have ha : HasGevreyDerivBoundAt a x η (C * B / (2 * c))
      (2 * max ((2 : ℝ) ^ (1 + η) * B) (B * (1 + C / c))) := by
    have h := ((hf.deriv hη hC hB).const_mul (1 / 2)).mul_max
      (hf.inv hη hC hB hc hcx) hη (by positivity) (by positivity)
      (by positivity) (by positivity)
    convert h using 1
    norm_num
    ring
  have hdiff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := by
    have h1 : ContDiffAt ℝ 1 f x := hf.smooth.of_le (by simp)
    filter_upwards [h1.eventually (by norm_num)] with y hy
    exact hy.differentiableAt (by norm_num)
  have hpos : ∀ᶠ y in 𝓝 x, 0 < f y :=
    hf.smooth.continuousAt.eventually (lt_mem_nhds hx)
  have hode : _root_.deriv (fun y ↦ Real.sqrt (f y)) =ᶠ[𝓝 x]
      (fun y ↦ a y * Real.sqrt (f y)) := by
    filter_upwards [hdiff, hpos] with y hdy hpy
    rw [(hdy.hasDerivAt.sqrt hpy.ne').deriv]
    dsimp [a]
    have hs : Real.sqrt (f y) ≠ 0 := (Real.sqrt_pos.mpr hpy).ne'
    field_simp
    rw [Real.sq_sqrt hpy.le]
  have hzero : |Real.sqrt (f x)| ≤ Real.sqrt C := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    apply Real.sqrt_le_sqrt
    simpa only [iteratedDeriv_zero, pow_zero, mul_one, gevreyWeight_zero,
      abs_of_pos hx] using hf.bound 0
  exact hasGevreyDerivBoundAt_of_linear_ode (hf.smooth.sqrt hx.ne') ha hode hzero
    hη (Real.sqrt_nonneg _) (by positivity) (by positivity)

end OptimalConvergenceRates.StretchedExponentialConvergence
