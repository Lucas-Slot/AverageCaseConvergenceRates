import OptimalConvergenceRates.AverageCase.UpperBounds.ExpectationSplit

/-!
# Square-order bounds from the expectation split

This file specializes the good/bad-event expectation estimate at `t = 1 / k` and
hierarchy order `s = k ^ 2`.  The conditioned contribution then decays as `k⁻¹²`
and the fallback contribution as `k⁻¹⁰`.
-/

open MeasureTheory
open scoped ProbabilityTheory

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan

/-- The expectation split yields a common `k⁻¹⁰` bound at square hierarchy orders for
both the raw and Bombieri--Weyl-normalized Kostlan models. -/
theorem exists_kostlan_square_bounds {n D : ℕ} (hn : 3 ≤ n)
    (htail : HasNormalizedSmallHessianTail n D)
    (hconditioned : HasConditionedCertificateExponentFive n D) :
    ∃ C : ℝ, ∃ k₀ : ℕ, 0 < C ∧
      ∀ k : ℕ, k₀ ≤ k →
        (law n D)[fun G : Form n D ↦ sphereSOSError G.toMvPolynomial (k ^ 2)] ≤
            C / (k : ℝ) ^ 10 ∧
        (law n D)[fun G : Form n D ↦
            sphereSOSError G.bwNormalize.toMvPolynomial (k ^ 2)] ≤
          C / (k : ℝ) ^ 10 := by
  obtain ⟨A, B, t₀, s₀, hA, hB, ht₀, hs₀, hsplit⟩ :=
    exists_kostlan_expectation_split_bounds hn htail hconditioned
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / t₀)
  let C := A * (meanRadius n D + 1) + B
  let k₀ := max s₀ (max K 1)
  have hmean : 0 ≤ meanRadius n D := meanRadius_nonneg n D
  have hC : 0 < C := by
    dsimp [C]
    have : 0 < meanRadius n D + 1 := by linarith
    positivity
  refine ⟨C, k₀, hC, ?_⟩
  intro k hk
  have hs₀k : s₀ ≤ k := (le_max_left s₀ (max K 1)).trans hk
  have hKk : K ≤ k := (le_max_left K 1).trans
    ((le_max_right s₀ (max K 1)).trans hk)
  have hkpos : 0 < k := (lt_of_lt_of_le (by simp) ((le_max_right K 1).trans
    ((le_max_right s₀ (max K 1)).trans hk)))
  have hkreal : 0 < (k : ℝ) := Nat.cast_pos.2 hkpos
  have hsquare : s₀ ≤ k ^ 2 := by
    have hkk : k ≤ k ^ 2 := by nlinarith
    exact hs₀k.trans hkk
  have htpos : 0 < (1 / (k : ℝ)) := by positivity
  have htupper : 1 / (k : ℝ) < t₀ := by
    apply (div_lt_iff₀ hkreal).2
    have hKt : 1 < (K : ℝ) * t₀ := by
      have hKreal : 1 / t₀ < (K : ℝ) := by exact_mod_cast hK
      exact (div_lt_iff₀ ht₀).1 hKreal
    have hcast : (K : ℝ) ≤ k := by exact_mod_cast hKk
    nlinarith
  obtain ⟨hraw, hnormalized⟩ := hsplit (1 / (k : ℝ)) (k ^ 2) htpos htupper hsquare
  have hraw' :
      (law n D)[fun G : Form n D ↦ sphereSOSError G.toMvPolynomial (k ^ 2)] ≤
        A * meanRadius n D / (k : ℝ) ^ 12 + B / (k : ℝ) ^ 10 := by
    calc
      (law n D)[fun G : Form n D ↦ sphereSOSError G.toMvPolynomial (k ^ 2)] ≤
          A * meanRadius n D /
              ((1 / (k : ℝ)) ^ 36 * ((k ^ 2 : ℕ) : ℝ) ^ 24) +
            B * (1 / (k : ℝ)) ^ 2 / ((k ^ 2 : ℕ) : ℝ) ^ 4 := hraw
      _ = A * meanRadius n D / (k : ℝ) ^ 12 + B / (k : ℝ) ^ 10 := by
        push_cast
        field_simp
  have hnormalized' :
      (law n D)[fun G : Form n D ↦
          sphereSOSError G.bwNormalize.toMvPolynomial (k ^ 2)] ≤
        A / (k : ℝ) ^ 12 + B / (k : ℝ) ^ 10 := by
    calc
      (law n D)[fun G : Form n D ↦
          sphereSOSError G.bwNormalize.toMvPolynomial (k ^ 2)] ≤
          A / ((1 / (k : ℝ)) ^ 36 * ((k ^ 2 : ℕ) : ℝ) ^ 24) +
            B * (1 / (k : ℝ)) ^ 2 / ((k ^ 2 : ℕ) : ℝ) ^ 4 := hnormalized
      _ = A / (k : ℝ) ^ 12 + B / (k : ℝ) ^ 10 := by
        push_cast
        field_simp
  have hpow : (k : ℝ) ^ 10 ≤ (k : ℝ) ^ 12 := by
    have hkone : (1 : ℝ) ≤ k := by exact_mod_cast hkpos
    exact pow_le_pow_right₀ hkone (by omega)
  have hinv : 1 / (k : ℝ) ^ 12 ≤ 1 / (k : ℝ) ^ 10 := by
    exact div_le_div_of_nonneg_left zero_le_one (pow_pos hkreal 10) hpow
  have hinv' : ((k : ℝ) ^ 12)⁻¹ ≤ ((k : ℝ) ^ 10)⁻¹ := by
    simpa only [one_div] using hinv
  refine ⟨?_, ?_⟩
  · calc
      (law n D)[fun G : Form n D ↦ sphereSOSError G.toMvPolynomial (k ^ 2)] ≤
          A * meanRadius n D / (k : ℝ) ^ 12 + B / (k : ℝ) ^ 10 := hraw'
      _ ≤ A * meanRadius n D / (k : ℝ) ^ 10 + B / (k : ℝ) ^ 10 := by
        apply add_le_add_left
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hinv' (mul_nonneg hA.le hmean)
      _ ≤ C / (k : ℝ) ^ 10 := by
        dsimp [C]
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ (pow_pos hkreal 10).le
        nlinarith
  · calc
      (law n D)[fun G : Form n D ↦
          sphereSOSError G.bwNormalize.toMvPolynomial (k ^ 2)] ≤
          A / (k : ℝ) ^ 12 + B / (k : ℝ) ^ 10 := hnormalized'
      _ ≤ A / (k : ℝ) ^ 10 + B / (k : ℝ) ^ 10 := by
        apply add_le_add_left
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hinv' hA.le
      _ ≤ C / (k : ℝ) ^ 10 := by
        dsimp [C]
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ (pow_pos hkreal 10).le
        nlinarith

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
