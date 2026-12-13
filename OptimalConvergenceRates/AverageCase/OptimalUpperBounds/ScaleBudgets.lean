import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Scale calculations for the point and flag counts and the sum over planar stops. -/

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- Dividing the probability of the jet box by the volume swept out by a flag
removes the dependence on the dimension of the hard subspace. Writing the
negative power as division by `a³` also covers a zero-dimensional hard block. -/
theorem incidence_scale {r a : ℝ} (hr : 0 < r) (ha : 0 < a) (h : ℕ) :
    (r ^ (20 + 4*h) * a ^ (11+h)) / (r ^ (6+4*h) * a ^ h / a ^ 3) =
      r ^ 14 * a ^ 14 := by
  rw [show 20 + 4*h = 14 + (6+4*h) by omega, pow_add, pow_add a 11 h]
  field_simp

/-- The expected planar shift on one shell has order 32 independently of
the preceding splitting scale. -/
theorem planar_shell_scale {r a : ℝ} (ha : 0 < a) :
    r ^ 14 * a ^ 14 * (r ^ 5 / a) * (r / a) ^ 13 = r ^ 32 := by
  field_simp

/-- Sum over all dyadic scales from `1` down to physical resolution `r`. -/
theorem planar_shell_sum {r K : ℝ} (hr : 0 < r) (hK : 0 ≤ K) (m : ℕ)
    (hscale : r ≤ (2 : ℝ)⁻¹ ^ m) (shift : ℕ → ℝ)
    (hs : ∀ j ≤ m, let a := (2 : ℝ)⁻¹ ^ j
      shift j ≤ K * (r ^ 14 * a ^ 14 * (r ^ 5 / a) * (r / a) ^ 13)) :
    ∑ j ∈ Finset.range (m+1), shift j ≤
      (1 + |Real.log r| / Real.log 2) * K * r ^ 32 := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl := Real.log_le_log hr hscale
  rw [Real.log_pow, Real.log_inv] at hl
  have hm : (m : ℝ) ≤ |Real.log r| / Real.log 2 :=
    (le_div_iff₀ hp).mpr (by nlinarith [neg_le_abs (Real.log r)])
  calc
    _ ≤ ∑ j ∈ Finset.range (m+1), K * r ^ 32 := by
      apply Finset.sum_le_sum
      intro j hj
      simpa only [planar_shell_scale (by positivity : 0 < (2 : ℝ)⁻¹ ^ j)] using
        hs j (by simpa using Finset.mem_range.mp hj)
    _ = ((m : ℝ) + 1) * (K * r ^ 32) := by simp
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hK (by positivity))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
