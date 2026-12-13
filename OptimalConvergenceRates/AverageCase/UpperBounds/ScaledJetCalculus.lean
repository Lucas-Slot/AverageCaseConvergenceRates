import OptimalConvergenceRates.AverageCase.UpperBounds.ScaledCalculus
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Scale-aware finite-order jet calculus

This module gives reusable pointwise scaled-jet contracts and a product theorem valid at
arbitrary finite order, including the order twenty-four patch construction.
-/

open Finset
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def HasScaledJetBoundAt (q : ℕ) (t M : ℝ) (f : E → ℝ) (x : E) : Prop :=
  ContDiff ℝ q f ∧ 0 < t ∧ 0 ≤ M ∧
    ∀ j : ℕ, j ≤ q → ‖iteratedFDeriv ℝ j f x‖ * t ^ j ≤ M

theorem scaledJetBound_mul_order {q j : ℕ} {t Mf Mg : ℝ}
    {f g : E → ℝ} {x : E}
    (ht : 0 < t) (hMf : 0 ≤ Mf)
    (hf : ContDiff ℝ q f) (hg : ContDiff ℝ q g)
    (hfbound : ∀ i : ℕ, i ≤ q → ‖iteratedFDeriv ℝ i f x‖ * t ^ i ≤ Mf)
    (hgbound : ∀ i : ℕ, i ≤ q → ‖iteratedFDeriv ℝ i g x‖ * t ^ i ≤ Mg)
    (hj : j ≤ q) :
    ‖iteratedFDeriv ℝ j (fun y ↦ f y * g y) x‖ * t ^ j ≤
      (2 : ℝ) ^ j * Mf * Mg := by
  have hbase := norm_iteratedFDeriv_mul_le hf hg x (by exact_mod_cast hj)
  have hscaled := mul_le_mul_of_nonneg_right hbase (pow_nonneg ht.le j)
  calc
    ‖iteratedFDeriv ℝ j (fun y ↦ f y * g y) x‖ * t ^ j ≤
        (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (j - i) g x‖) *
          t ^ j := hscaled
    _ = ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
          (‖iteratedFDeriv ℝ i f x‖ * t ^ i) *
          (‖iteratedFDeriv ℝ (j - i) g x‖ * t ^ (j - i)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      have hij : i ≤ j := Finset.mem_range_succ_iff.mp hi
      rw [show t ^ j = t ^ i * t ^ (j - i) by
        rw [← pow_add, Nat.add_sub_of_le hij]]
      ring
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * Mf * Mg := by
      apply Finset.sum_le_sum
      intro i hi
      have hij : i ≤ j := Finset.mem_range_succ_iff.mp hi
      have hchoose : 0 ≤ (j.choose i : ℝ) := by positivity
      have hfi := hfbound i (hij.trans hj)
      have hgi := hgbound (j - i) ((Nat.sub_le j i).trans hj)
      gcongr
    _ = (2 : ℝ) ^ j * Mf * Mg := by
      simp_rw [mul_assoc]
      rw [← Finset.sum_mul]
      congr 1
      exact_mod_cast Nat.sum_range_choose j

theorem HasScaledJetBoundAt.mul {q : ℕ} {t Mf Mg : ℝ}
    {f g : E → ℝ} {x : E}
    (hf : HasScaledJetBoundAt q t Mf f x)
    (hg : HasScaledJetBoundAt q t Mg g x) :
    HasScaledJetBoundAt q t ((2 : ℝ) ^ q * Mf * Mg) (fun y ↦ f y * g y) x := by
  refine ⟨hf.1.mul hg.1, hf.2.1,
    mul_nonneg (mul_nonneg (by positivity) hf.2.2.1) hg.2.2.1, ?_⟩
  intro j hj
  calc
    ‖iteratedFDeriv ℝ j (fun y ↦ f y * g y) x‖ * t ^ j ≤
        (2 : ℝ) ^ j * Mf * Mg :=
      scaledJetBound_mul_order hf.2.1 hf.2.2.1 hf.1 hg.1
        hf.2.2.2 hg.2.2.2 hj
    _ ≤ (2 : ℝ) ^ q * Mf * Mg := by
      apply mul_le_mul_of_nonneg_right _ hg.2.2.1
      apply mul_le_mul_of_nonneg_right _ hf.2.2.1
      exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj

end UpperBounds
end AverageCase
end OptimalConvergenceRates
