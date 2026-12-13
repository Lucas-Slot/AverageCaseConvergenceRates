import OptimalConvergenceRates.StretchedExponentialConvergence.GevreyScalar

/-!
# Quantitative partitions of squares

Normalize an ordinary cutoff and its complement to a pair whose squares sum to one.
Disjoint local transitions then give a global partition with one exterior factor.
-/

noncomputable section

open Finset
open scoped ContDiff Topology

namespace OptimalConvergenceRates.StretchedExponentialConvergence

/-- The denominator before taking a square root. -/
def partitionDenominator (t : ℝ) : ℝ := t ^ 2 + (1 - t) ^ 2

theorem partitionDenominator_lower (t : ℝ) : 1 / 2 ≤ partitionDenominator t := by
  unfold partitionDenominator
  nlinarith [sq_nonneg (t - 1 / 2)]

theorem partitionDenominator_pos (t : ℝ) : 0 < partitionDenominator t :=
  lt_of_lt_of_le (by norm_num) (partitionDenominator_lower t)

theorem sqrt_partitionDenominator_lower (t : ℝ) :
    1 / 2 ≤ Real.sqrt (partitionDenominator t) := by
  have hsq := Real.sq_sqrt (partitionDenominator_pos t).le
  have hnonneg := Real.sqrt_nonneg (partitionDenominator t)
  nlinarith [partitionDenominator_lower t]

/-- The local component of a normalized partition. -/
def partitionLocal (t : ℝ) : ℝ := t / Real.sqrt (partitionDenominator t)

/-- The complementary component of a normalized partition. -/
def partitionExterior (t : ℝ) : ℝ := (1 - t) / Real.sqrt (partitionDenominator t)

theorem partitionLocal_sq_add_partitionExterior_sq (t : ℝ) :
    partitionLocal t ^ 2 + partitionExterior t ^ 2 = 1 := by
  unfold partitionLocal partitionExterior
  rw [div_pow, div_pow, ← add_div, ← partitionDenominator,
    Real.sq_sqrt (partitionDenominator_pos t).le, div_self (partitionDenominator_pos t).ne']

@[simp] theorem partitionLocal_zero : partitionLocal 0 = 0 := by
  simp [partitionLocal]

@[simp] theorem partitionLocal_one : partitionLocal 1 = 1 := by
  norm_num [partitionLocal, partitionDenominator]

@[simp] theorem partitionExterior_zero : partitionExterior 0 = 1 := by
  norm_num [partitionExterior, partitionDenominator]

@[simp] theorem partitionExterior_one : partitionExterior 1 = 0 := by
  simp [partitionExterior]

theorem contDiff_partitionLocal : ContDiff ℝ ∞ partitionLocal := by
  apply contDiff_id.div
  · exact ((contDiff_id.pow 2).add ((contDiff_const.sub contDiff_id).pow 2)).sqrt
      (fun t ↦ (partitionDenominator_pos t).ne')
  · exact fun t ↦ (Real.sqrt_pos.mpr (partitionDenominator_pos t)).ne'

theorem contDiff_partitionExterior : ContDiff ℝ ∞ partitionExterior := by
  apply (contDiff_const.sub contDiff_id).div
  · exact ((contDiff_id.pow 2).add ((contDiff_const.sub contDiff_id).pow 2)).sqrt
      (fun t ↦ (partitionDenominator_pos t).ne')
  · exact fun t ↦ (Real.sqrt_pos.mpr (partitionDenominator_pos t)).ne'

/-- A uniform amplitude for both normalized components. -/
def partitionAmplitude (C : ℝ) : ℝ := 2 * (1 + C)

/-- The amplitude used for the denominator's derivative estimates. -/
def partitionDenominatorAmplitude (C : ℝ) : ℝ := C * C + (1 + C) * (1 + C)

/-- The explicit derivative base for normalizing a scalar Gevrey cutoff. -/
def partitionBase (η C B : ℝ) : ℝ :=
  2 * max B
    (sqrtGevreyBase η (partitionDenominatorAmplitude C) (2 * B) (1 / 2) *
      (1 + Real.sqrt (partitionDenominatorAmplitude C) / (1 / 2)))

theorem partitionAmplitude_pos {C : ℝ} (hC : 0 ≤ C) : 0 < partitionAmplitude C := by
  unfold partitionAmplitude
  positivity

/-- Normalizing a cutoff preserves its Gevrey order with explicit common budgets. -/
theorem HasGevreyDerivBoundAt.partition {f : ℝ → ℝ} {x η C B : ℝ}
    (hf : HasGevreyDerivBoundAt f x η C B) (hη : 0 ≤ η) (hC : 0 ≤ C)
    (hB : 0 ≤ B) :
    HasGevreyDerivBoundAt (fun y ↦ partitionLocal (f y)) x η
      (partitionAmplitude C) (partitionBase η C B) ∧
    HasGevreyDerivBoundAt (fun y ↦ partitionExterior (f y)) x η
      (partitionAmplitude C) (partitionBase η C B) := by
  have hone : HasGevreyDerivBoundAt (fun _ : ℝ ↦ (1 : ℝ)) x η 1 B := by
    simpa using HasGevreyDerivBoundAt.const 1 x η B hB
  have hcomp := hone.add hf.neg
  have hden : HasGevreyDerivBoundAt (fun y ↦ partitionDenominator (f y)) x η
      (partitionDenominatorAmplitude C) (2 * B) := by
    have h := (hf.mul hf hη hC hC hB).add
      (hcomp.mul hcomp hη (by positivity) (by positivity) hB)
    simpa only [partitionDenominator, partitionDenominatorAmplitude, sub_eq_add_neg,
      pow_two] using h
  have hdenC : 0 ≤ partitionDenominatorAmplitude C := by
    unfold partitionDenominatorAmplitude
    positivity
  have hsqrt := hden.sqrt hη hdenC (by positivity) (by norm_num : (0 : ℝ) < 1 / 2)
    (partitionDenominator_lower (f x))
  have hbase : 0 ≤ sqrtGevreyBase η (partitionDenominatorAmplitude C) (2 * B)
      (1 / 2) := by
    unfold sqrtGevreyBase
    positivity
  have hleft := (hf.mono_amplitude (by linarith : C ≤ 1 + C) hB).div hsqrt
    hη (by positivity) (Real.sqrt_nonneg _) hB hbase (by norm_num : (0 : ℝ) < 1 / 2)
    (sqrt_partitionDenominator_lower (f x))
  have hright := hcomp.div hsqrt hη (by positivity) (Real.sqrt_nonneg _) hB hbase
    (by norm_num : (0 : ℝ) < 1 / 2) (sqrt_partitionDenominator_lower (f x))
  constructor
  · convert hleft using 1 <;> simp [partitionLocal, partitionAmplitude, partitionBase] ; ring
  · convert hright using 1 <;>
      simp [partitionExterior, partitionAmplitude, partitionBase, sub_eq_add_neg] ; ring

/-- Disjoint local transitions produce a partition with one exterior term. -/
theorem disjoint_partition_of_squares {ι : Type*} (s : Finset ι) (u v : ι → ℝ)
    (hpair : ∀ i ∈ s, u i ^ 2 + v i ^ 2 = 1)
    (hdisjoint : ∀ i ∈ s, ∀ j ∈ s, v i ≠ 1 → v j ≠ 1 → i = j) :
    (1 + ∑ i ∈ s, (v i - 1)) ^ 2 + ∑ i ∈ s, u i ^ 2 = 1 := by
  classical
  by_cases hactive : ∃ i ∈ s, v i ≠ 1
  · obtain ⟨i, hi, hvi⟩ := hactive
    have hvj (j : ι) (hj : j ∈ s) (hji : j ≠ i) : v j = 1 := by
      by_contra hvj
      exact hji (hdisjoint j hj i hi hvj hvi)
    have hvs : ∑ j ∈ s, (v j - 1) = v i - 1 := by
      apply sum_eq_single i
      · intro j hj hji
        simp [hvj j hj hji]
      · exact fun h ↦ (h hi).elim
    have hus : ∑ j ∈ s, u j ^ 2 = u i ^ 2 := by
      apply sum_eq_single i
      · intro j hj hji
        have h := hpair j hj
        rw [hvj j hj hji] at h
        nlinarith
      · exact fun h ↦ (h hi).elim
    rw [hvs, hus]
    nlinarith [hpair i hi]
  · have hv : ∀ i ∈ s, v i = 1 := by simpa using hactive
    have hvs : ∑ i ∈ s, (v i - 1) = 0 := sum_eq_zero (by simp_all)
    have hus : ∑ i ∈ s, u i ^ 2 = 0 := by
      apply sum_eq_zero
      intro i hi
      have h := hpair i hi
      rw [hv i hi] at h
      nlinarith
    rw [hvs, hus]
    norm_num

end OptimalConvergenceRates.StretchedExponentialConvergence
