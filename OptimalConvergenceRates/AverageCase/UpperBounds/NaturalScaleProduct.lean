import OptimalConvergenceRates.AverageCase.UpperBounds.HighOrderProduct
import OptimalConvergenceRates.AverageCase.UpperBounds.PatchWeightJets
import OptimalConvergenceRates.AverageCase.UpperBounds.RootNaturalScale
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.Chebyshev

/-! Multiplying natural-scale scalar jets by ordinary scale-`t` cutoff jets. -/

open Finset Set
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

/-- A scale-`t` cutoff costs less than a natural-scale square-root factor: because `t ≤ 1`,
its squared order-`i` loss `t⁻²ⁱ` is absorbed by the available `t^(3i)`. -/
theorem naturalScale_mul_of_scaledJet
    {m q : ℕ} {t B A : ℝ}
    {f g : (Fin m → ℝ) → ℝ} {x : Fin m → ℝ}
    (ht1 : t ≤ 1)
    (hf : HasScaledJetBoundAt q t B f x)
    (hgSmooth : ContDiff ℝ q g)
    (hA : 0 ≤ A)
    (hg : ∀ j, j ≤ q →
      t ^ (3 * j) * ‖iteratedFDeriv ℝ j g x‖ ^ 2 ≤ A ^ 2) :
    ∀ j, j ≤ q →
      t ^ (3 * j) *
          ‖iteratedFDeriv ℝ j (fun y ↦ f y * g y) x‖ ^ 2 ≤
        (((q : ℝ) + 1) * (2 : ℝ) ^ q * B * A) ^ 2 := by
  intro j hjq
  let a : ℕ → ℝ := fun i ↦ (j.choose i : ℝ) *
    ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (j - i) g x‖
  have hbase : ‖iteratedFDeriv ℝ j (fun y ↦ f y * g y) x‖ ≤
      ∑ i ∈ Finset.range (j + 1), a i := by
    dsimp [a]
    exact norm_iteratedFDeriv_mul_le_of_contDiffAt_order
      (show ContDiffAt ℝ j f x from
        (hf.1.of_le (by exact_mod_cast hjq)).contDiffAt)
      (show ContDiffAt ℝ j g x from
        (hgSmooth.of_le (by exact_mod_cast hjq)).contDiffAt)
  have ha_nonneg (i : ℕ) : 0 ≤ a i := by
    dsimp [a]
    positivity
  have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range (j + 1), a i :=
    Finset.sum_nonneg fun i _hi ↦ ha_nonneg i
  have hbaseSq : ‖iteratedFDeriv ℝ j (fun y ↦ f y * g y) x‖ ^ 2 ≤
      (∑ i ∈ Finset.range (j + 1), a i) ^ 2 := by
    exact (sq_le_sq₀ (norm_nonneg _) hsum_nonneg).2 hbase
  have hsumSq : (∑ i ∈ Finset.range (j + 1), a i) ^ 2 ≤
      (j + 1 : ℕ) * ∑ i ∈ Finset.range (j + 1), (a i) ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq
      (s := Finset.range (j + 1)) (f := a)
  have hterm (i : ℕ) (hi : i ∈ Finset.range (j + 1)) :
      t ^ (3 * j) * (a i) ^ 2 ≤
        (((2 : ℝ) ^ q) * B * A) ^ 2 := by
    have hij : i ≤ j := Finset.mem_range_succ_iff.mp hi
    let k : ℕ := j - i
    have hik : i + k = j := by dsimp [k]; omega
    have hikq : k ≤ q := by dsimp [k]; omega
    have hifq : i ≤ q := hij.trans hjq
    let Fi : ℝ := ‖iteratedFDeriv ℝ i f x‖
    let Gk : ℝ := ‖iteratedFDeriv ℝ k g x‖
    have hfi := hf.2.2.2 i hifq
    have hfiNonneg : 0 ≤ Fi * t ^ i :=
      mul_nonneg (by dsimp [Fi]; exact norm_nonneg _) (pow_nonneg hf.2.1.le _)
    have hfiSq : (Fi * t ^ i) ^ 2 ≤ B ^ 2 := by
      change Fi * t ^ i ≤ B at hfi
      nlinarith
    have htpow : t ^ (3 * i) ≤ t ^ (2 * i) :=
      pow_le_pow_of_le_one hf.2.1.le ht1 (by omega)
    have hfiNatural : t ^ (3 * i) * Fi ^ 2 ≤ B ^ 2 := by
      calc
        t ^ (3 * i) * Fi ^ 2 ≤ t ^ (2 * i) * Fi ^ 2 := by
          exact mul_le_mul_of_nonneg_right htpow (sq_nonneg _)
        _ = (Fi * t ^ i) ^ 2 := by
          rw [show 2 * i = i + i by omega, pow_add, mul_pow]
          ring
        _ ≤ B ^ 2 := hfiSq
    have hgNatural : t ^ (3 * k) * Gk ^ 2 ≤ A ^ 2 := by
      dsimp [Gk]
      exact hg k hikq
    have hproduct : t ^ (3 * j) * (Fi ^ 2 * Gk ^ 2) ≤ B ^ 2 * A ^ 2 := by
      have hexp : 3 * j = 3 * i + 3 * k := by omega
      calc
        t ^ (3 * j) * (Fi ^ 2 * Gk ^ 2) =
            (t ^ (3 * i) * Fi ^ 2) * (t ^ (3 * k) * Gk ^ 2) := by
              rw [hexp, pow_add]
              ring
        _ ≤ B ^ 2 * A ^ 2 :=
          mul_le_mul hfiNatural hgNatural
            (mul_nonneg (pow_nonneg hf.2.1.le _) (sq_nonneg _))
            (sq_nonneg B)
    have hchooseNat : j.choose i ≤ 2 ^ q :=
      (Nat.choose_le_two_pow j i).trans (Nat.pow_le_pow_right (by omega) hjq)
    have hchoose : (j.choose i : ℝ) ≤ (2 : ℝ) ^ q := by
      exact_mod_cast hchooseNat
    have hchoose0 : 0 ≤ (j.choose i : ℝ) := by positivity
    have hpowchoose : (j.choose i : ℝ) ^ 2 ≤ ((2 : ℝ) ^ q) ^ 2 :=
      (sq_le_sq₀ hchoose0 (pow_nonneg (by norm_num) q)).2 hchoose
    change t ^ (3 * j) *
        (((j.choose i : ℝ) * Fi * Gk) ^ 2) ≤ _
    calc
      t ^ (3 * j) * (((j.choose i : ℝ) * Fi * Gk) ^ 2) =
          (j.choose i : ℝ) ^ 2 *
            (t ^ (3 * j) * (Fi ^ 2 * Gk ^ 2)) := by ring
      _ ≤ ((2 : ℝ) ^ q) ^ 2 * (B ^ 2 * A ^ 2) :=
        mul_le_mul hpowchoose hproduct
          (mul_nonneg (pow_nonneg hf.2.1.le _) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
          (sq_nonneg ((2 : ℝ) ^ q))
      _ = (((2 : ℝ) ^ q) * B * A) ^ 2 := by ring
  let K : ℝ := ((2 : ℝ) ^ q) * B * A
  have hKnonneg : 0 ≤ K := by
    dsimp [K]
    exact mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) hf.2.2.1) hA
  calc
    t ^ (3 * j) * ‖iteratedFDeriv ℝ j (fun y ↦ f y * g y) x‖ ^ 2 ≤
        t ^ (3 * j) * (∑ i ∈ Finset.range (j + 1), a i) ^ 2 := by
          exact mul_le_mul_of_nonneg_left hbaseSq (pow_nonneg hf.2.1.le _)
    _ ≤ t ^ (3 * j) *
        ((j + 1 : ℕ) * ∑ i ∈ Finset.range (j + 1), (a i) ^ 2) := by
          exact mul_le_mul_of_nonneg_left hsumSq (pow_nonneg hf.2.1.le _)
    _ = ((j : ℝ) + 1) *
        ∑ i ∈ Finset.range (j + 1), (t ^ (3 * j) * (a i) ^ 2) := by
          simp_rw [Finset.mul_sum]
          push_cast
          ring
    _ ≤ ((j : ℝ) + 1) * ∑ _i ∈ Finset.range (j + 1), K ^ 2 := by
          gcongr with i hi
          exact hterm i hi
    _ = (((j : ℝ) + 1) * K) ^ 2 := by
          simp
          ring
    _ ≤ (((q : ℝ) + 1) * K) ^ 2 := by
          apply (sq_le_sq₀ (mul_nonneg (by positivity) hKnonneg)
            (mul_nonneg (by positivity) hKnonneg)).2
          gcongr
    _ = (((q : ℝ) + 1) * (2 : ℝ) ^ q * B * A) ^ 2 := by
          dsimp [K]
          ring

end OptimalConvergenceRates.AverageCase.UpperBounds
