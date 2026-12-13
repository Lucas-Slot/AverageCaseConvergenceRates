import Mathlib.Analysis.Analytic.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! Real polynomials obtained by restricting a complex multilinear Taylor series to a real plane. -/

noncomputable section

open Finset MvPolynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private def basisVector {n : ℕ} (i : Fin n) : Fin n → ℂ := Pi.single i 1

def diagonalPolynomial {n k : ℕ} (A : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ Fin n → ℂ) ℂ) :
    MvPolynomial (Fin n) ℝ :=
  ∑ s : Fin k → Fin n, C (A (fun j ↦ basisVector (s j))).re * ∏ j, X (s j)

theorem diagonalPolynomial_homogeneous {n k : ℕ}
    (A : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ Fin n → ℂ) ℂ) :
    (diagonalPolynomial A).IsHomogeneous k := by
  apply IsHomogeneous.sum
  intro s _
  apply IsHomogeneous.C_mul
  simpa using IsHomogeneous.prod univ (fun j ↦ X (s j) : Fin k → MvPolynomial (Fin n) ℝ)
    (fun _ ↦ 1) (fun j _ ↦ isHomogeneous_X (R := ℝ) (s j))

theorem eval_diagonalPolynomial {n k : ℕ}
    (A : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ Fin n → ℂ) ℂ) (x : Fin n → ℝ) :
    eval x (diagonalPolynomial A) = (A (fun _ ↦ fun i ↦ (x i:ℂ))).re := by
  have he : (fun i ↦ (x i:ℂ)) = ∑ i, (x i:ℂ) • basisVector i := by
    funext j
    simp [basisVector, Finset.sum_apply, Pi.single_apply]
  let g (_ : Fin k) (i : Fin n) := (x i:ℂ) • basisVector i
  have h := A.toMultilinearMap.map_sum g
  have h' (s : Fin k → Fin n) : A (fun j ↦ g j (s j)) =
      (∏ j, (x (s j):ℂ)) * A (fun j ↦ basisVector (s j)) :=
    A.toMultilinearMap.map_smul_univ (fun j ↦ (x (s j):ℂ)) _
  change A (fun j ↦ ∑ i, g j i) = ∑ s : Fin k → Fin n, A (fun j ↦ g j (s j)) at h
  have h0 : A (fun _ : Fin k ↦ fun i ↦ (x i:ℂ)) = ∑ s : Fin k → Fin n,
      (∏ j, (x (s j):ℂ)) * A (fun j ↦ basisVector (s j)) := by
    calc _ = A (fun j ↦ ∑ i, g j i) := congrArg A (funext fun _ ↦ he)
         _ = _ := h.trans (sum_congr rfl fun s _ ↦ h' s)
  rw [h0,diagonalPolynomial,map_sum,Complex.re_sum]
  apply sum_congr rfl
  intro s _
  rw [show (∏ j, (x (s j):ℂ)) = ((∏ j, x (s j):ℝ):ℂ) by push_cast; rfl]
  simp only [map_mul, eval_C, map_prod, eval_X, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  ring

def realTaylor {n : ℕ} (p : FormalMultilinearSeries ℂ (Fin n → ℂ) ℂ) (m : ℕ) :
    MvPolynomial (Fin n) ℝ := ∑ k ∈ range (m+1), diagonalPolynomial (p k)

theorem realTaylor_degree {n : ℕ} (p : FormalMultilinearSeries ℂ (Fin n → ℂ) ℂ) (m : ℕ) :
    (realTaylor p m).totalDegree ≤ m := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro k hk
  exact (diagonalPolynomial_homogeneous _).totalDegree_le.trans (by have := mem_range.mp hk; omega)

theorem eval_realTaylor {n : ℕ} (p : FormalMultilinearSeries ℂ (Fin n → ℂ) ℂ) (m : ℕ)
    (x : Fin n → ℝ) : eval x (realTaylor p m) =
      (∑ k ∈ range (m+1), p k (fun _ ↦ fun i ↦ (x i:ℂ))).re := by
  simp [realTaylor, eval_diagonalPolynomial]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
