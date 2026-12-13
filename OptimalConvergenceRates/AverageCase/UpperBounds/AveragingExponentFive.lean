/-
  Square-order averaging and interpolation for the exponent-five conclusion.
-/
import Mathlib.Data.Nat.Sqrt
import OptimalConvergenceRates.AverageCase.UpperBounds.ConditionedCertificate

open MeasureTheory
open scoped ProbabilityTheory

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan

/-- Expected order-`s` sphere-SOS error of a degree-`D` Kostlan form in `n` variables. -/
def kostlanMeanGap (n D s : ℕ) : ℝ :=
  (law n D)[fun G : Form n D ↦ sphereSOSError G.toMvPolynomial s]

/-- Expected order-`s` sphere-SOS error after Bombieri--Weyl normalization of a Kostlan form. -/
def normalizedKostlanMeanGap (n D s : ℕ) : ℝ :=
  (law n D)[fun G : Form n D ↦ sphereSOSError G.bwNormalize.toMvPolynomial s]

/-- A nonincreasing sequence bounded by `C / k¹⁰` at square indices is bounded by a
constant times `(s+1)⁻⁵` at every sufficiently large index. -/
theorem antitone_fifth_power_bound_of_square_bound
    (E : ℕ → ℝ) (C : ℝ) (k₀ : ℕ) (hC : 0 < C)
    (hanti : Antitone E)
    (hsquare : ∀ k : ℕ, max k₀ 1 ≤ k → E (k ^ 2) ≤ C / (k : ℝ) ^ 10) :
    ∃ C' : ℝ, ∃ s₀ : ℕ, 0 < C' ∧
      ∀ s : ℕ, s₀ ≤ s → E s ≤ C' / ((s : ℝ) + 1) ^ 5 := by
  let K := max k₀ 1
  refine ⟨C * 4 ^ 5, K ^ 2, mul_pos hC (by positivity), ?_⟩
  intro s hs
  let k := Nat.sqrt s
  have hk_sq : k ^ 2 ≤ s := by
    exact Nat.sqrt_le' s
  have hKk : K ≤ k := by
    apply (Nat.le_sqrt').2
    exact hs
  have hkpos : 0 < k := lt_of_lt_of_le (by simp [K]) hKk
  have hkreal : 0 < (k : ℝ) := Nat.cast_pos.2 hkpos
  have hs_succ : s + 1 ≤ (k + 1) ^ 2 := by
    exact Nat.succ_le_iff.2 (Nat.lt_succ_sqrt' s)
  have hsreal : (s : ℝ) + 1 ≤ 4 * (k : ℝ) ^ 2 := by
    have hs_succ_real : (s : ℝ) + 1 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast hs_succ
    have hkone : (1 : ℝ) ≤ k := by exact_mod_cast hkpos
    calc
      (s : ℝ) + 1 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := hs_succ_real
      _ ≤ 4 * (k : ℝ) ^ 2 := by
        push_cast
        nlinarith
  have hpow : ((s : ℝ) + 1) ^ 5 ≤ 4 ^ 5 * (k : ℝ) ^ 10 := by
    calc
      ((s : ℝ) + 1) ^ 5 ≤ (4 * (k : ℝ) ^ 2) ^ 5 := by gcongr
      _ = 4 ^ 5 * (k : ℝ) ^ 10 := by ring
  have hkpow : 0 < (k : ℝ) ^ 10 := pow_pos hkreal _
  have hspow : 0 < ((s : ℝ) + 1) ^ 5 := by positivity
  have hcross : C * ((s : ℝ) + 1) ^ 5 ≤
      (C * 4 ^ 5) * (k : ℝ) ^ 10 := by
    calc
      C * ((s : ℝ) + 1) ^ 5 ≤ C * (4 ^ 5 * (k : ℝ) ^ 10) :=
        mul_le_mul_of_nonneg_left hpow hC.le
      _ = (C * 4 ^ 5) * (k : ℝ) ^ 10 := by ring
  calc
    E s ≤ E (k ^ 2) := hanti hk_sq
    _ ≤ C / (k : ℝ) ^ 10 := hsquare k hKk
    _ ≤ (C * 4 ^ 5) / ((s : ℝ) + 1) ^ 5 := by
      exact (div_le_div_iff₀ hkpow hspow).2 hcross

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
