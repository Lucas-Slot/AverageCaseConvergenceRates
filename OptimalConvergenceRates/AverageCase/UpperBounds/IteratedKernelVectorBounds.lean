import OptimalConvergenceRates.AverageCase.UpperBounds.IteratedKernelContinuity
import OptimalConvergenceRates.QuarticConvergence.PutinarCube.PositiveKernelContraction

/-!
# Dimension-free bounds for iterated kernel filters

The positive normalized kernel contracts finite Euclidean families. Iterating the Boolean
recurrence therefore bounds the filtered family by `(2 ^ m - 1) * M`, with no dependence on
the number of coordinates.
-/

open Finset

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open QuarticConvergence SphereBallTransfers

/-- The normalized kernel contracts the pointwise Euclidean norm of a finite continuous
family. -/
theorem norm_normalizedSphereKernelOperator_family_le {n N : ℕ} (hn : 2 ≤ n)
    (p k : ℕ) (base : sphereSet n) (b : Fin N → sphereSet n → ℝ)
    (hb : ∀ i, Continuous (b i)) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ y, ‖finiteEuclideanVector b y‖ ≤ M) (x : sphereSet n) :
    ‖finiteEuclideanVector
        (fun i y ↦ normalizedSphereKernelOperator p k base (b i) y) x‖ ≤ M := by
  have hsquare := normalizedZonalKernel_squareFunction_contraction hn p k base x b hb
    (M ^ 2) (sq_nonneg M) (fun y ↦ by
      rw [← finiteEuclideanVector_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (hbound y) 2)
  have hnormsq :
      ‖finiteEuclideanVector
          (fun i y ↦ normalizedSphereKernelOperator p k base (b i) y) x‖ ^ 2 ≤ M ^ 2 := by
    rw [finiteEuclideanVector_norm_sq]
    simpa [normalizedSphereKernelOperator] using hsquare
  nlinarith [norm_nonneg
    (finiteEuclideanVector
      (fun i y ↦ normalizedSphereKernelOperator p k base (b i) y) x)]

/-- Every finite Boolean iterate has a dimension-free Euclidean sup bound. The factor
`2 ^ m - 1` is the direct recurrence bound for `T_{m+1} = T_m + K (I - T_m)`. -/
theorem norm_booleanIterate_normalizedSphereKernelOperator_family_le
    {n N : ℕ} (hn : 2 ≤ n) (p k : ℕ) (base : sphereSet n)
    (b : Fin N → sphereSet n → ℝ) (hb : ∀ i, Continuous (b i))
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ y, ‖finiteEuclideanVector b y‖ ≤ M)
    (m : ℕ) (x : sphereSet n) :
    ‖finiteEuclideanVector
        (fun i y ↦ booleanIterate (normalizedSphereKernelOperator p k base) m (b i) y) x‖ ≤
      ((2 : ℝ) ^ m - 1) * M := by
  induction m generalizing x with
  | zero =>
      have hz : finiteEuclideanVector
          (fun i y ↦ booleanIterate (normalizedSphereKernelOperator p k base) 0 (b i) y) x =
            0 := by
        ext i
        simp [finiteEuclideanVector_apply]
      rw [hz]
      norm_num
  | succ m ih =>
      let K := normalizedSphereKernelOperator p k base
      let q : Fin N → sphereSet n → ℝ := fun i ↦ booleanIterate K m (b i)
      let r : Fin N → sphereSet n → ℝ := fun i y ↦ b i y - q i y
      have hqcont : ∀ i, Continuous (q i) := fun i ↦
        continuous_booleanIterate_normalizedSphereKernelOperator
          (by omega) p k base m (b i) (hb i)
      have hrcont : ∀ i, Continuous (r i) := fun i ↦ (hb i).sub (hqcont i)
      have hrbound (y : sphereSet n) :
          ‖finiteEuclideanVector r y‖ ≤ (2 : ℝ) ^ m * M := by
        have hrvec : finiteEuclideanVector r y =
            finiteEuclideanVector b y - finiteEuclideanVector q y := by
          ext i
          simp [r, q, finiteEuclideanVector_apply]
        rw [hrvec]
        calc
          ‖finiteEuclideanVector b y - finiteEuclideanVector q y‖ ≤
              ‖finiteEuclideanVector b y‖ + ‖finiteEuclideanVector q y‖ :=
            norm_sub_le _ _
          _ ≤ M + ((2 : ℝ) ^ m - 1) * M := add_le_add (hbound y) (ih y)
          _ = (2 : ℝ) ^ m * M := by ring
      have hKr := norm_normalizedSphereKernelOperator_family_le hn p k base r hrcont
        (mul_nonneg (by positivity) hM) hrbound x
      have hsuccvec :
          finiteEuclideanVector
              (fun i y ↦ booleanIterate K (m + 1) (b i) y) x =
            finiteEuclideanVector q x +
              finiteEuclideanVector (fun i y ↦ K (r i) y) x := by
        ext i
        simp only [finiteEuclideanVector_apply, booleanIterate_succ]
        change q i x + K (b i - q i) x = q i x + K (r i) x
        congr 2
      change ‖finiteEuclideanVector
          (fun i y ↦ booleanIterate K (m + 1) (b i) y) x‖ ≤ _
      rw [hsuccvec]
      calc
        ‖finiteEuclideanVector q x + finiteEuclideanVector (fun i y ↦ K (r i) y) x‖ ≤
            ‖finiteEuclideanVector q x‖ +
              ‖finiteEuclideanVector (fun i y ↦ K (r i) y) x‖ := norm_add_le _ _
        _ ≤ ((2 : ℝ) ^ m - 1) * M + (2 : ℝ) ^ m * M := add_le_add (ih x) hKr
        _ = ((2 : ℝ) ^ (m + 1) - 1) * M := by rw [pow_succ]; ring

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
