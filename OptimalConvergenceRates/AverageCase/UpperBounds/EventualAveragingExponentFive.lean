import OptimalConvergenceRates.AverageCase.UpperBounds.AveragingExponentFive
import OptimalConvergenceRates.AverageCase.UpperBounds.SquareBounds

/-!
# Eventual monotonicity and exponent-five interpolation

The real-valued SOS gap is monotone once the hierarchy is feasible.  This variant of the
square-order interpolation lemma therefore assumes monotonicity only beyond a fixed order.
-/

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

/-- A sequence that is eventually nonincreasing and has a `k⁻¹⁰` bound at square indices
has an `(s+1)⁻⁵` bound at every sufficiently large index. -/
theorem eventually_antitone_fifth_power_bound_of_square_bound
    (E : ℕ → ℝ) (C : ℝ) (k₀ monotoneFrom : ℕ) (hC : 0 < C)
    (hanti : ∀ {r s : ℕ}, monotoneFrom ≤ r → r ≤ s → E s ≤ E r)
    (hsquare : ∀ k : ℕ, k₀ ≤ k → E (k ^ 2) ≤ C / (k : ℝ) ^ 10) :
    ∃ C' : ℝ, ∃ s₀ : ℕ, 0 < C' ∧
      ∀ s : ℕ, s₀ ≤ s → E s ≤ C' / ((s : ℝ) + 1) ^ 5 := by
  let K := max (max k₀ monotoneFrom) 1
  refine ⟨C * 4 ^ 5, K ^ 2, mul_pos hC (by positivity), ?_⟩
  intro s hs
  let k := Nat.sqrt s
  have hk_sq : k ^ 2 ≤ s := Nat.sqrt_le' s
  have hKk : K ≤ k := by
    apply (Nat.le_sqrt').2
    exact hs
  have hk₀k : k₀ ≤ k :=
    (le_max_left k₀ monotoneFrom).trans (le_max_left (max k₀ monotoneFrom) 1) |>.trans hKk
  have hmonok : monotoneFrom ≤ k :=
    (le_max_right k₀ monotoneFrom).trans (le_max_left (max k₀ monotoneFrom) 1) |>.trans hKk
  have hkpos : 0 < k :=
    lt_of_lt_of_le (by simp [K]) hKk
  have hkk_sq : k ≤ k ^ 2 := by nlinarith
  have hmono_sq : monotoneFrom ≤ k ^ 2 := hmonok.trans hkk_sq
  have hkreal : 0 < (k : ℝ) := Nat.cast_pos.2 hkpos
  have hs_succ : s + 1 ≤ (k + 1) ^ 2 :=
    Nat.succ_le_iff.2 (Nat.lt_succ_sqrt' s)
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
    E s ≤ E (k ^ 2) := hanti hmono_sq hk_sq
    _ ≤ C / (k : ℝ) ^ 10 := hsquare k hk₀k
    _ ≤ (C * 4 ^ 5) / ((s : ℝ) + 1) ^ 5 := by
      exact (div_le_div_iff₀ hkpow hspow).2 hcross

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
