import OptimalConvergenceRates.StretchedExponentialConvergence.GevreyCutoff
import OptimalConvergenceRates.StretchedExponentialConvergence.OrderOptimization
import OptimalConvergenceRates.StretchedExponentialConvergence.GevreyCalculus
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Explicit derivative polynomials for the flat exponential

The derivative recurrence has nonnegative integer coefficients. Its coefficient
bound retains the factorial denominator needed to preserve the Gevrey order.
-/

noncomputable section

namespace OptimalConvergenceRates.StretchedExponentialConvergence

open Polynomial Finset

/-- The derivative polynomial in the variable `-x⁻ᵃ`. Its coefficients are natural numbers. -/
def flatDerivativePolynomial (a : ℕ) : ℕ → Polynomial ℕ
  | 0 => 1
  | k + 1 => C k * flatDerivativePolynomial a k +
      C a * (X * ((flatDerivativePolynomial a k).derivative + flatDerivativePolynomial a k))

theorem flatDerivativePolynomial_coeff_succ_zero (a k : ℕ) :
    (flatDerivativePolynomial a (k + 1)).coeff 0 =
      k * (flatDerivativePolynomial a k).coeff 0 := by
  simp [flatDerivativePolynomial]

theorem flatDerivativePolynomial_coeff_succ_succ (a k j : ℕ) :
    (flatDerivativePolynomial a (k + 1)).coeff (j + 1) =
      (k + a * (j + 1)) * (flatDerivativePolynomial a k).coeff (j + 1) +
        a * (flatDerivativePolynomial a k).coeff j := by
  simp only [flatDerivativePolynomial, coeff_add, coeff_C_mul, coeff_X_mul,
    coeff_derivative, Nat.cast_id]
  ring

theorem flatDerivativePolynomial_coeff_eq_zero (a k j : ℕ) (hkj : k < j) :
    (flatDerivativePolynomial a k).coeff j = 0 := by
  induction k generalizing j with
  | zero => simp [flatDerivativePolynomial, Polynomial.coeff_one, ne_of_gt hkj]
  | succ k ih =>
      cases j with
      | zero => omega
      | succ j =>
          rw [flatDerivativePolynomial_coeff_succ_succ,
            ih (j + 1) (by omega), ih j (by omega)]
          simp

/-- The factorial-normalized coefficients have a uniform binomial majorant. -/
theorem flatDerivativePolynomial_coeff_mul_factorial_le (a k j : ℕ) :
    (flatDerivativePolynomial a k).coeff j * j.factorial ≤
      (a + 1) ^ k * k.factorial * k.choose j := by
  induction k generalizing j with
  | zero =>
      cases j <;> simp [flatDerivativePolynomial, Polynomial.coeff_one]
  | succ k ih =>
      by_cases hj : k + 1 < j
      · rw [flatDerivativePolynomial_coeff_eq_zero a (k + 1) j hj]
        simp only [zero_mul, Nat.zero_le]
      have hjk : j ≤ k + 1 := by omega
      cases j with
      | zero =>
          rw [flatDerivativePolynomial_coeff_succ_zero]
          simp only [Nat.factorial_zero, Nat.choose_zero_right, mul_one]
          have hi : (flatDerivativePolynomial a k).coeff 0 ≤ (a + 1) ^ k * k.factorial := by
            simpa using ih 0
          calc
            k * (flatDerivativePolynomial a k).coeff 0 ≤
                k * ((a + 1) ^ k * k.factorial) := Nat.mul_le_mul_left k hi
            _ ≤ ((a + 1) * (k + 1)) * ((a + 1) ^ k * k.factorial) := by
              exact Nat.mul_le_mul_right _ (by nlinarith)
            _ = (a + 1) ^ (k + 1) * (k + 1).factorial := by
              rw [pow_succ, Nat.factorial_succ]
              ring
      | succ j =>
          have hfirst : k + a * (j + 1) ≤ (a + 1) * (k + 1) := by
            have h := Nat.mul_le_mul_left a hjk
            nlinarith
          have hsecond : a * (j + 1) ≤ (a + 1) * (k + 1) := by
            have h := Nat.mul_le_mul_left a hjk
            nlinarith
          rw [flatDerivativePolynomial_coeff_succ_succ, Nat.factorial_succ,
            Nat.choose_succ_succ]
          calc
            ((k + a * (j + 1)) * (flatDerivativePolynomial a k).coeff (j + 1) +
                a * (flatDerivativePolynomial a k).coeff j) * ((j + 1) * j.factorial) =
                (k + a * (j + 1)) *
                    ((flatDerivativePolynomial a k).coeff (j + 1) * (j + 1).factorial) +
                  (a * (j + 1)) *
                    ((flatDerivativePolynomial a k).coeff j * j.factorial) := by
              rw [Nat.factorial_succ]
              ring
            _ ≤ ((a + 1) * (k + 1)) *
                  ((a + 1) ^ k * k.factorial * k.choose (j + 1)) +
                ((a + 1) * (k + 1)) *
                  ((a + 1) ^ k * k.factorial * k.choose j) :=
              Nat.add_le_add (Nat.mul_le_mul hfirst (ih (j + 1)))
                (Nat.mul_le_mul hsecond (ih j))
            _ = (a + 1) ^ (k + 1) * ((k + 1) * k.factorial) *
                  (k.choose j + k.choose (j + 1)) := by
              rw [pow_succ]
              ring

/-- The same derivative polynomial with real coefficients. -/
def flatDerivativePolynomialReal (a k : ℕ) : Polynomial ℝ :=
  (flatDerivativePolynomial a k).map (Nat.castRingHom ℝ)

theorem flatDerivativePolynomialReal_succ (a k : ℕ) :
    flatDerivativePolynomialReal a (k + 1) =
      C (k : ℝ) * flatDerivativePolynomialReal a k +
        C (a : ℝ) * (X * ((flatDerivativePolynomialReal a k).derivative +
          flatDerivativePolynomialReal a k)) := by
  simp only [flatDerivativePolynomialReal, flatDerivativePolynomial, Polynomial.map_add,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, ← Polynomial.derivative_map]
  rfl

theorem flatDerivativePolynomialReal_natDegree_le (a k : ℕ) :
    (flatDerivativePolynomialReal a k).natDegree ≤ k := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  simp only [flatDerivativePolynomialReal, Polynomial.coeff_map,
    flatDerivativePolynomial_coeff_eq_zero a k j hj, map_zero]

/-- The explicit expression for the positive-side derivative of order `k`. -/
def flatDerivativeExpression (a k : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ k * (x⁻¹) ^ k *
    (flatDerivativePolynomialReal a k).eval (-(x⁻¹) ^ a) * Real.exp (-(x⁻¹) ^ a)

theorem hasDerivAt_inv_pow (k : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ (y⁻¹) ^ k) (-(k : ℝ) * (x⁻¹) ^ (k + 1)) x := by
  convert (hasDerivAt_inv hx).pow k using 1
  rw [← inv_pow]
  cases k with
  | zero => simp
  | succ k =>
      simp only [Nat.succ_sub_one, pow_succ]
      ring

theorem hasDerivAt_flatDerivativeExpression (a k : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (flatDerivativeExpression a k) (flatDerivativeExpression a (k + 1) x) x := by
  have ht := hasDerivAt_inv_pow k hx
  have hu := (hasDerivAt_inv_pow a hx).neg
  have hp := ((flatDerivativePolynomialReal a k).hasDerivAt (-(x⁻¹) ^ a)).comp x hu
  have hf := hu.exp
  convert (((ht.const_mul ((-1 : ℝ) ^ k)).mul hp).mul hf) using 1
  · rfl
  · simp only [flatDerivativeExpression, flatDerivativePolynomialReal_succ,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      pow_succ, Function.comp_apply, Pi.neg_apply, Pi.mul_apply]
    ring

theorem iteratedDeriv_flatPower_pos (a k : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv k (flatPower a) x = flatDerivativeExpression a k x := by
  induction k generalizing x with
  | zero =>
      simp only [iteratedDeriv_zero, flatDerivativeExpression, flatDerivativePolynomialReal,
        flatDerivativePolynomial, Polynomial.map_one, Polynomial.eval_one, pow_zero, one_mul,
        mul_one, flatPower, expNegInvGlue, ite_eq_right (not_le.mpr (pow_pos hx a)), inv_pow]
  | succ k ih =>
      rw [iteratedDeriv_succ]
      have heq : iteratedDeriv k (flatPower a) =ᶠ[nhds x] flatDerivativeExpression a k := by
        filter_upwards [lt_mem_nhds hx] with y hy
        exact ih hy
      rw [heq.deriv_eq]
      exact (hasDerivAt_flatDerivativeExpression a k hx.ne').deriv

theorem iteratedDeriv_flatPower_zero_of_nonpos {a : ℕ} (ha : Odd a) (k : ℕ)
    {x : ℝ} (hx : x ≤ 0) : iteratedDeriv k (flatPower a) x = 0 := by
  have hneg : Set.Iio (0 : ℝ) ⊆ {y | iteratedDeriv k (flatPower a) y = 0} := by
    intro y hy
    change iteratedDeriv k (flatPower a) y = 0
    have heq : flatPower a =ᶠ[nhds y] fun _ ↦ (0 : ℝ) := by
      filter_upwards [gt_mem_nhds hy] with z hz
      exact flatPower_zero_of_nonpos ha hz.le
    rw [heq.iteratedDeriv_eq k]
    exact iteratedDeriv_fun_const_zero
  have hcontinuous : Continuous (iteratedDeriv k (flatPower a)) :=
    (contDiff_flatPower a k).continuous_iteratedDeriv' k
  have hclosed : IsClosed {y : ℝ | iteratedDeriv k (flatPower a) y = 0} :=
    isClosed_eq hcontinuous continuous_const
  have hmem : x ∈ closure (Set.Iio (0 : ℝ)) := by
    rw [closure_Iio]
    exact hx
  exact closure_minimal hneg hclosed hmem

/-- Half of the exponential decay absorbs a monomial with its precise factorial. -/
theorem pow_mul_exp_neg_half_le_factorial {u : ℝ} (hu : 0 ≤ u) (j : ℕ) :
    u ^ j * Real.exp (-u / 2) ≤ (2 : ℝ) ^ j * j.factorial := by
  have h := Real.pow_div_factorial_le_exp (u / 2) (by positivity) j
  have h' : (u / 2) ^ j ≤ Real.exp (u / 2) * j.factorial :=
    (div_le_iff₀ (by positivity : (0 : ℝ) < j.factorial)).mp h
  have h'' := mul_le_mul_of_nonneg_right h' (Real.exp_pos (-u / 2)).le
  have hexp : Real.exp (u / 2) * Real.exp (-u / 2) = 1 := by
    rw [← Real.exp_add]
    rw [show u / 2 + -u / 2 = 0 by ring, Real.exp_zero]
  have hfactor : (u / 2) ^ j * Real.exp (-u / 2) ≤ (j.factorial : ℝ) := by
    nlinarith [h'']
  calc
    u ^ j * Real.exp (-u / 2) =
        (2 : ℝ) ^ j * ((u / 2) ^ j * Real.exp (-u / 2)) := by
      rw [← mul_assoc, ← mul_pow]
      congr 2
      ring
    _ ≤ (2 : ℝ) ^ j * j.factorial :=
      mul_le_mul_of_nonneg_left hfactor (by positivity)

/-- The derivative polynomial costs only an exponential base after half of the
flat exponential has absorbed its monomials. -/
theorem flatDerivativePolynomialReal_eval_bound (a k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    |(flatDerivativePolynomialReal a k).eval (-u)| * Real.exp (-u / 2) ≤
      (3 * (a + 1) : ℝ) ^ k * k.factorial := by
  have hdegree : (flatDerivativePolynomialReal a k).natDegree < k + 1 :=
    lt_of_le_of_lt (flatDerivativePolynomialReal_natDegree_le a k) (Nat.lt_succ_self k)
  have hcoeff (j : ℕ) :
      ((flatDerivativePolynomial a k).coeff j : ℝ) * j.factorial ≤
        ((a + 1 : ℕ) : ℝ) ^ k * k.factorial * k.choose j := by
    exact_mod_cast flatDerivativePolynomial_coeff_mul_factorial_le a k j
  rw [Polynomial.eval_eq_sum_range' hdegree]
  calc
    |∑ j ∈ range (k + 1), (flatDerivativePolynomialReal a k).coeff j * (-u) ^ j| *
        Real.exp (-u / 2) ≤
        (∑ j ∈ range (k + 1),
          |(flatDerivativePolynomialReal a k).coeff j * (-u) ^ j|) *
            Real.exp (-u / 2) :=
      mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.exp_pos _).le
    _ = ∑ j ∈ range (k + 1),
          (((flatDerivativePolynomial a k).coeff j : ℝ) * u ^ j * Real.exp (-u / 2)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      simp [flatDerivativePolynomialReal, abs_mul, abs_pow, abs_of_nonneg hu]
    _ ≤ ∑ j ∈ range (k + 1),
          (((a + 1 : ℕ) : ℝ) ^ k * k.factorial * k.choose j * (2 : ℝ) ^ j) := by
      apply Finset.sum_le_sum
      intro j hj
      calc
        ((flatDerivativePolynomial a k).coeff j : ℝ) * u ^ j * Real.exp (-u / 2) ≤
            ((flatDerivativePolynomial a k).coeff j : ℝ) *
              ((2 : ℝ) ^ j * j.factorial) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (pow_mul_exp_neg_half_le_factorial hu j)
            (Nat.cast_nonneg _)
        _ ≤ (((a + 1 : ℕ) : ℝ) ^ k * k.factorial * k.choose j) * (2 : ℝ) ^ j := by
          nlinarith [mul_le_mul_of_nonneg_right (hcoeff j) (by positivity : 0 ≤ (2 : ℝ) ^ j)]
    _ = (3 * (a + 1) : ℝ) ^ k * k.factorial := by
      have hsum : (∑ j ∈ range (k + 1), (k.choose j : ℝ) * (2 : ℝ) ^ j) = 3 ^ k := by
        simpa only [one_pow, mul_one, one_mul, mul_comm,
          show (2 : ℝ) + 1 = 3 by norm_num] using
          (add_pow (2 : ℝ) 1 k).symm
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum, ← Finset.mul_sum, hsum]
      simp only [Nat.cast_add, Nat.cast_one, mul_pow]
      ring

/-- The remaining half exponential supplies the fractional derivative growth. -/
theorem rpow_mul_exp_neg_half_le_order {a k : ℕ} {η u : ℝ}
    (ha : 1 ≤ a) (hk : 1 ≤ k) (hη : 1 / (a : ℝ) ≤ η) (hu : 0 ≤ u) :
    u ^ ((k : ℝ) / a) * Real.exp (-u / 2) ≤
      (2 : ℝ) ^ k * (k : ℝ) ^ (η * (k : ℝ)) := by
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  let r : ℝ := (k : ℝ) / a
  have hr : 0 ≤ r := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hrk : r ≤ (k : ℝ) := div_le_self (Nat.cast_nonneg _) haR
  have hrη : r ≤ η * (k : ℝ) := by
    calc r = (1 / (a : ℝ)) * k := by dsimp [r]; ring
      _ ≤ η * k := mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg _)
  have hbase : r / (1 / 2) ≤ 2 * (k : ℝ) := by
    calc r / (1 / 2) = 2 * r := by ring
      _ ≤ 2 * k := mul_le_mul_of_nonneg_left hrk (by norm_num)
  have hhalf : -(1 / 2 : ℝ) * u = -u / 2 := by ring
  have hmax := rpow_mul_exp_neg_mul_le hu hr (by norm_num : (0 : ℝ) < 1 / 2)
  rw [hhalf] at hmax
  calc
    u ^ r * Real.exp (-u / 2) ≤ (r / (1 / 2)) ^ r * Real.exp (-r) := hmax
    _ ≤ (r / (1 / 2)) ^ r := by
      apply mul_le_of_le_one_right (Real.rpow_nonneg (by positivity) _)
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr)
    _ ≤ (2 * (k : ℝ)) ^ r := Real.rpow_le_rpow (by positivity) hbase hr
    _ = (2 : ℝ) ^ r * (k : ℝ) ^ r := Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)
    _ ≤ (2 : ℝ) ^ k * (k : ℝ) ^ (η * (k : ℝ)) := by
      apply mul_le_mul _ (Real.rpow_le_rpow_of_exponent_le hkR hrη)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
      simpa only [Real.rpow_natCast] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hrk

/-- Explicit positive-side derivative bound, retaining Gevrey order `1 + η`. -/
theorem abs_iteratedDeriv_flatPower_pos_le {a k : ℕ} {η x : ℝ}
    (ha : 1 ≤ a) (hk : 1 ≤ k) (hη : 1 / (a : ℝ) ≤ η) (hx : 0 < x) :
    |iteratedDeriv k (flatPower a) x| ≤
      (6 * (a + 1) : ℝ) ^ k * k.factorial * (k : ℝ) ^ (η * (k : ℝ)) := by
  have ht : 0 < x⁻¹ := inv_pos.mpr hx
  have haR : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  have hpower : (x⁻¹) ^ k = ((x⁻¹) ^ a) ^ ((k : ℝ) / a) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    congr 1
    field_simp
  let u : ℝ := (x⁻¹) ^ a
  have hu : 0 ≤ u := (pow_pos ht a).le
  have hexp : Real.exp (-u) = Real.exp (-u / 2) * Real.exp (-u / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [iteratedDeriv_flatPower_pos a k hx]
  calc
    |flatDerivativeExpression a k x| =
        (u ^ ((k : ℝ) / a) * Real.exp (-u / 2)) *
          (|(flatDerivativePolynomialReal a k).eval (-u)| * Real.exp (-u / 2)) := by
      simp only [flatDerivativeExpression, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_of_pos ht, abs_of_pos (Real.exp_pos _)]
      rw [hpower]
      change u ^ ((k : ℝ) / a) * |(flatDerivativePolynomialReal a k).eval (-u)| *
        Real.exp (-u) = _
      rw [hexp]
      ring
    _ ≤ ((2 : ℝ) ^ k * (k : ℝ) ^ (η * (k : ℝ))) *
          ((3 * (a + 1) : ℝ) ^ k * k.factorial) :=
      mul_le_mul (rpow_mul_exp_neg_half_le_order ha hk hη hu)
        (flatDerivativePolynomialReal_eval_bound a k hu) (by positivity) (by positivity)
    _ = (6 * (a + 1) : ℝ) ^ k * k.factorial * (k : ℝ) ^ (η * (k : ℝ)) := by
      rw [show (6 * (a + 1) : ℝ) = 2 * (3 * (a + 1)) by ring]
      simp only [mul_pow]
      ring

/-- Global all-order bound for an odd flat power, including the zero derivative. -/
theorem abs_iteratedDeriv_flatPower_le {a : ℕ} (ha : Odd a) {η : ℝ}
    (hη : 1 / (a : ℝ) ≤ η) (k : ℕ) (x : ℝ) :
    |iteratedDeriv k (flatPower a) x| ≤
      (6 * (a + 1) : ℝ) ^ k * k.factorial * (k : ℝ) ^ (η * (k : ℝ)) := by
  have ha1 : 1 ≤ a := by obtain ⟨m, hm⟩ := ha; omega
  by_cases hk : k = 0
  · subst k
    simp only [iteratedDeriv_zero, pow_zero, Nat.factorial_zero, Nat.cast_zero,
      Nat.cast_one, mul_zero, Real.rpow_zero, mul_one]
    rw [abs_of_nonneg (flatPower_nonneg a x)]
    exact flatPower_le_one a x
  rcases le_or_gt x 0 with hx | hx
  · rw [iteratedDeriv_flatPower_zero_of_nonpos ha k hx, abs_zero]
    positivity
  · exact abs_iteratedDeriv_flatPower_pos_le ha1 (by omega) hη hx

/-- Factorial-form Gevrey bound, with the conversion cost explicit in the base. -/
theorem abs_iteratedDeriv_flatPower_le_gevreyWeight {a : ℕ} (ha : Odd a) {η : ℝ}
    (hη : 1 / (a : ℝ) ≤ η) (k : ℕ) (x : ℝ) :
    |iteratedDeriv k (flatPower a) x| ≤
      (6 * (a + 1) * Real.exp η : ℝ) ^ k * gevreyWeight η k := by
  have hηnonneg : 0 ≤ η := (by positivity : (0 : ℝ) ≤ 1 / (a : ℝ)).trans hη
  have hweight := order_rpow_le_exp_mul_factorial_rpow hηnonneg k
  rw [mul_comm (k : ℝ) η] at hweight
  calc
    |iteratedDeriv k (flatPower a) x| ≤
        (6 * (a + 1) : ℝ) ^ k * k.factorial * (k : ℝ) ^ (η * (k : ℝ)) :=
      abs_iteratedDeriv_flatPower_le ha hη k x
    _ ≤ (6 * (a + 1) : ℝ) ^ k * k.factorial *
          (Real.exp (η * (k : ℝ)) * (k.factorial : ℝ) ^ η) :=
      mul_le_mul_of_nonneg_left hweight (by positivity)
    _ = (6 * (a + 1) * Real.exp η : ℝ) ^ k * gevreyWeight η k := by
      rw [gevreyWeight, mul_comm η (k : ℝ), Real.exp_nat_mul]
      simp only [mul_pow]
      ring

/-- The same bound for the norm of the iterated Fréchet derivative. -/
theorem norm_iteratedFDeriv_flatPower_le_gevreyWeight {a : ℕ} (ha : Odd a) {η : ℝ}
    (hη : 1 / (a : ℝ) ≤ η) (k : ℕ) (x : ℝ) :
    ‖iteratedFDeriv ℝ k (flatPower a) x‖ ≤
      (6 * (a + 1) * Real.exp η : ℝ) ^ k * gevreyWeight η k := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  exact abs_iteratedDeriv_flatPower_le_gevreyWeight ha hη k x

end OptimalConvergenceRates.StretchedExponentialConvergence
