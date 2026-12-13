import OptimalConvergenceRates.AverageCase.UpperBounds.AmbientJetFactorConstruction
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Componentwise bounds for higher derivatives of finite Euclidean vectors. -/

open Finset Set
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

open QuarticConvergence

theorem euclidean_norm_le_sum_norm {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) :
    ‖v‖ ≤ ∑ i, ‖v i‖ := by
  have hsq : ‖v‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
  have hsumSq : ∑ i, ‖v i‖ ^ 2 ≤ (∑ i, ‖v i‖) ^ 2 :=
    sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _
  apply (sq_le_sq₀ (norm_nonneg v) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).1
  rw [hsq]
  exact hsumSq

/-- The operator norm of a vector-valued iterated derivative is at most the sum of the
operator norms of its scalar coordinate derivatives. -/
theorem norm_iteratedFDeriv_finiteEuclideanVector_le_sum
    {n N q j : ℕ} (g : Fin N → (Fin n → ℝ) → ℝ)
    (hg : ∀ i, ContDiff ℝ q (g i)) (hj : j ≤ q) (x : Fin n → ℝ) :
    ‖iteratedFDeriv ℝ j (finiteEuclideanVector (fun i y ↦ g i y)) x‖ ≤
      ∑ i, ‖iteratedFDeriv ℝ j (g i) x‖ := by
  let F : (Fin n → ℝ) → EuclideanSpace ℝ (Fin N) :=
    finiteEuclideanVector (fun i y ↦ g i y)
  let L := iteratedFDeriv ℝ j F x
  let C : ℝ := ∑ i, ‖iteratedFDeriv ℝ j (g i) x‖
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hcoord (i : Fin N) (m : Fin j → (Fin n → ℝ)) :
      (L m) i = iteratedFDeriv ℝ j (g i) x m := by
    let p : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := EuclideanSpace.proj i
    have hcomp : g i = p ∘ F := by
      funext y
      simp [p, F, finiteEuclideanVector_apply]
    have hFdiff : ContDiff ℝ q F := contDiff_finiteEuclideanVector g hg
    have hderiv := p.iteratedFDeriv_comp_left (x := x)
      (hFdiff.contDiffAt : ContDiffAt ℝ q F x)
      (i := j) (by exact_mod_cast hj)
    rw [← hcomp] at hderiv
    have happ := congrArg (fun T ↦ T m) hderiv
    simpa [L, p] using happ.symm
  change ‖L‖ ≤ C
  apply ContinuousMultilinearMap.opNorm_le_bound hC
  intro m
  calc
    ‖L m‖ ≤ ∑ i, ‖(L m) i‖ := euclidean_norm_le_sum_norm (L m)
    _ = ∑ i, ‖iteratedFDeriv ℝ j (g i) x m‖ := by
      apply Finset.sum_congr rfl
      intro i _hi
      rw [hcoord i m]
    _ ≤ ∑ i, ‖iteratedFDeriv ℝ j (g i) x‖ * ∏ k, ‖m k‖ := by
      apply Finset.sum_le_sum
      intro i _hi
      exact ContinuousMultilinearMap.le_opNorm _ _
    _ = C * ∏ k, ‖m k‖ := by
      rw [Finset.sum_mul]

end OptimalConvergenceRates.AverageCase.UpperBounds
