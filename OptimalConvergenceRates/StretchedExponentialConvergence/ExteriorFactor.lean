import OptimalConvergenceRates.StretchedExponentialConvergence.LocalFactorJets
import OptimalConvergenceRates.StretchedExponentialConvergence.PartitionOfSquares

/-!
# The exterior square-root factor

A globally smooth safe square root is used only where it agrees locally with the
ordinary square root. On the remaining region the exterior cutoff vanishes locally.
Consequently no quantitative estimate for the safe extension enters the constants.
-/

noncomputable section

open Finset
open scoped ContDiff Topology

namespace OptimalConvergenceRates.StretchedExponentialConvergence

open AverageCase.UpperBounds

/-- Finite sums preserve a common derivative base and add their amplitudes. -/
theorem HasGevreyDerivBoundAt.finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {x η B : ℝ} {C : ι → ℝ}
    (hf : ∀ i ∈ s, HasGevreyDerivBoundAt (f i) x η (C i) B) :
    HasGevreyDerivBoundAt (fun y ↦ ∑ i ∈ s, f i y) x η (∑ i ∈ s, C i) B := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨by simp only [sum_empty]; exact contDiffAt_const, fun k ↦ ?_⟩
      simp
  | @insert i s hi ih =>
      have h := (hf i (mem_insert_self _ _)).add
        (ih (fun j hj ↦ hf j (mem_insert_of_mem hj)))
      simpa only [sum_insert hi] using h

/-- Any function vanishing locally has zero jets, with any nonnegative budgets. -/
theorem hasGevreyDerivBoundAt_of_eventually_zero {f : ℝ → ℝ} {x η C B : ℝ}
    (hf : f =ᶠ[𝓝 x] (fun _ ↦ 0)) (hC : 0 ≤ C) (hB : 0 ≤ B) :
    HasGevreyDerivBoundAt f x η C B := by
  have hz : HasGevreyDerivBoundAt (fun _ : ℝ ↦ (0 : ℝ)) x η 0 B := by
    simpa using HasGevreyDerivBoundAt.const 0 x η B hB
  exact (hz.mono_amplitude hC hB).congr_of_eventuallyEq hf

/-- Safe square roots are smooth at every order; only their qualitative extension is used. -/
theorem contDiff_safeSqrt_infty {a : ℝ} (ha : 0 < a) :
    ContDiff ℝ ∞ (safeSqrt a) := contDiff_infty.mpr (safeSqrt_contDiff ha)

/-- The global exterior square-root factor, defined even at zeros of `h`. -/
def exteriorSquareFactor {X : Type*} (β : ℝ) (v h : X → ℝ) (x : X) : ℝ :=
  v x * safeSqrt (β / 4) (h x)

theorem exteriorSquareFactor_sq {X : Type*} {β : ℝ} (hβ : 0 < β)
    (v h : X → ℝ) (x : X) (hgap : v x ≠ 0 → β ≤ h x) :
    exteriorSquareFactor β v h x ^ 2 = v x ^ 2 * h x := by
  by_cases hv : v x = 0
  · simp [exteriorSquareFactor, hv]
  · have hh := hgap hv
    rw [exteriorSquareFactor, mul_pow,
      safeSqrt_eq_sqrt (by positivity) (by linarith), Real.sq_sqrt (hβ.le.trans hh)]

theorem contDiff_exteriorSquareFactor {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {v h : E → ℝ} {β : ℝ} (hβ : 0 < β)
    (hv : ContDiff ℝ ∞ v) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (exteriorSquareFactor β v h) :=
  hv.mul ((contDiff_safeSqrt_infty (by positivity : 0 < β / 4)).comp hh)

/-- Common derivative base for an exterior factor. -/
def exteriorFactorBase (η β U Bh Bv : ℝ) : ℝ :=
  2 * max Bv (sqrtGevreyBase η U Bh β)

/-- At each point either the gap applies, or the cutoff vanishes on a neighborhood. -/
theorem hasGevreyDerivBoundAt_exteriorSquareFactor
    {v h : ℝ → ℝ} {x η β U Cv Bh Bv : ℝ}
    (hv : HasGevreyDerivBoundAt v x η Cv Bv)
    (hh : HasGevreyDerivBoundAt h x η U Bh)
    (hη : 0 ≤ η) (hβ : 0 < β) (hU : 0 ≤ U) (hCv : 0 ≤ Cv)
    (hBh : 0 ≤ Bh) (hBv : 0 ≤ Bv)
    (hregion : β ≤ h x ∨ v =ᶠ[𝓝 x] (fun _ ↦ 0)) :
    HasGevreyDerivBoundAt (exteriorSquareFactor β v h) x η
      (Cv * Real.sqrt U) (exteriorFactorBase η β U Bh Bv) := by
  rcases hregion with hgap | hzero
  · exact hv.mul_max
      (hh.safeSqrt_of_margin hη hU hBh hβ (by positivity : 0 < β / 4)
        (by linarith) hgap)
      hη hCv (Real.sqrt_nonneg U) hBv (sqrtGevreyBase_nonneg hβ hU hBh)
  · apply hasGevreyDerivBoundAt_of_eventually_zero
    · filter_upwards [hzero] with y hy
      simp [exteriorSquareFactor, hy]
    · positivity
    · unfold exteriorFactorBase
      exact mul_nonneg (by norm_num) (hBv.trans (le_max_left _ _))

/-- An exact partition turns local square identities into a global one. -/
theorem sum_local_squares_add_exterior {ι κ : Type*} [Fintype κ]
    (s : Finset ι) (u v : ι → ℝ) (g : ι → κ → ℝ) (h : ℝ)
    (hpartition : (1 + ∑ i ∈ s, (v i - 1)) ^ 2 + ∑ i ∈ s, u i ^ 2 = 1)
    (hlocal : ∀ i ∈ s, u i ≠ 0 → ∑ j, g i j ^ 2 = h) :
    (∑ i ∈ s, ∑ j, (u i * g i j) ^ 2) +
      (1 + ∑ i ∈ s, (v i - 1)) ^ 2 * h = h := by
  have hsum : (∑ i ∈ s, ∑ j, (u i * g i j) ^ 2) = (∑ i ∈ s, u i ^ 2) * h := by
    rw [Finset.sum_mul]
    apply sum_congr rfl
    intro i hi
    simp only [mul_pow, ← mul_sum]
    by_cases hu : u i = 0
    · simp [hu]
    · rw [hlocal i hi hu]
  rw [hsum]
  rw [← add_mul, add_comm, hpartition, one_mul]

end OptimalConvergenceRates.StretchedExponentialConvergence
