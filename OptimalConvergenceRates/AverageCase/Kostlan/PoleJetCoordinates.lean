import OptimalConvergenceRates.AverageCase.Kostlan.StandardCoordinates

/-!
# Kostlan coordinates for value and tangent gradient at a pole

At the last coordinate pole, the polynomial value and the `d` tangent-gradient components
use explicit, pairwise distinct monomial coordinates.  This file records those indices and
their Kostlan variances.  They are the independent standard coordinates used in the pole jet
law and, after orthogonal transport, at every point of the sphere.
-/

open Finset
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace Kostlan

/-- The pure last-coordinate monomial `X_last ^ D`. -/
def poleValueIndex (d D : ℕ) : MonomialIndex (d + 1) D :=
  ⟨Fin.lastCases ⟨D, Nat.lt_succ_self D⟩ (fun _ ↦ 0), by
    rw [Fin.sum_univ_castSucc]
    simp⟩

/-- The monomial `X_i * X_last ^ (D - 1)` supplying tangent derivative `i` at the pole. -/
def poleLinearIndex (d D : ℕ) (hD : 0 < D) (i : Fin d) :
    MonomialIndex (d + 1) D :=
  ⟨Fin.lastCases ⟨D - 1, Nat.sub_lt_succ D 1⟩
      (fun k ↦ if k = i then ⟨1, Nat.succ_lt_succ hD⟩ else 0), by
    classical
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
    calc
      (∑ k : Fin d,
          ((if k = i then ⟨1, Nat.succ_lt_succ hD⟩ else 0 : Fin (D + 1)) : ℕ)) +
          (D - 1) =
          (∑ k : Fin d, if k = i then 1 else 0) + (D - 1) := by
        congr 1
        apply Finset.sum_congr rfl
        intro k _hk
        split_ifs <;> rfl
      _ = 1 + (D - 1) := by simp
      _ = D := by omega⟩

@[simp]
theorem poleValueIndex_last (d D : ℕ) :
    ((poleValueIndex d D).1 (Fin.last d)).val = D := by
  simp [poleValueIndex]

@[simp]
theorem poleValueIndex_castSucc (d D : ℕ) (i : Fin d) :
    ((poleValueIndex d D).1 i.castSucc).val = 0 := by
  simp [poleValueIndex]

@[simp]
theorem poleLinearIndex_last (d D : ℕ) (hD : 0 < D) (i : Fin d) :
    ((poleLinearIndex d D hD i).1 (Fin.last d)).val = D - 1 := by
  simp [poleLinearIndex]

@[simp]
theorem poleLinearIndex_castSucc (d D : ℕ) (hD : 0 < D) (i j : Fin d) :
    ((poleLinearIndex d D hD i).1 j.castSucc).val = if j = i then 1 else 0 := by
  simp only [poleLinearIndex, Fin.lastCases_castSucc]
  split_ifs <;> rfl

theorem poleLinearIndex_injective (d D : ℕ) (hD : 0 < D) :
    Function.Injective (poleLinearIndex d D hD) := by
  intro i j hij
  by_contra hne
  have hcoord := congrArg
    (fun a : MonomialIndex (d + 1) D ↦ (a.1 i.castSucc).val) hij
  simp [poleLinearIndex_castSucc, hne] at hcoord

theorem poleValueIndex_ne_poleLinearIndex
    (d D : ℕ) (hD : 0 < D) (i : Fin d) :
    poleValueIndex d D ≠ poleLinearIndex d D hD i := by
  intro h
  have hcoord := congrArg
    (fun a : MonomialIndex (d + 1) D ↦ (a.1 i.castSucc).val) h
  simp [poleValueIndex_castSucc, poleLinearIndex_castSucc] at hcoord

/-- The pure pole-value coefficient has unit variance. -/
@[simp]
theorem variance_poleValueIndex (d D : ℕ) : variance (poleValueIndex d D) = 1 := by
  unfold variance
  rw [show ∏ i, (Nat.factorial ((poleValueIndex d D).1 i).val : NNReal) =
      (Nat.factorial D : NNReal) by
    rw [Fin.prod_univ_castSucc]
    simp [poleValueIndex]]
  exact div_self (by positivity)

/-- Every pole tangent-linear coefficient has variance `D`. -/
@[simp]
theorem variance_poleLinearIndex (d D : ℕ) (hD : 0 < D) (i : Fin d) :
    variance (poleLinearIndex d D hD i) = D := by
  unfold variance
  rw [show ∏ j, (Nat.factorial ((poleLinearIndex d D hD i).1 j).val : NNReal) =
      (Nat.factorial (D - 1) : NNReal) by
    rw [Fin.prod_univ_castSucc]
    simp only [poleLinearIndex, Fin.lastCases_last, Fin.lastCases_castSucc]
    rw [show ∏ j : Fin d,
        (Nat.factorial
          ((if j = i then ⟨1, Nat.succ_lt_succ hD⟩ else 0 : Fin (D + 1)).val) :
            NNReal) = 1 by
      apply Finset.prod_eq_one
      intro j _hj
      split_ifs <;> simp]
    simp]
  have hfactorial : Nat.factorial D = D * Nat.factorial (D - 1) := by
    conv_lhs => rw [show D = (D - 1) + 1 by omega, Nat.factorial_succ]
    congr 1
    omega
  rw [hfactorial, Nat.cast_mul, mul_div_cancel_right₀]
  positivity

@[simp]
theorem standardToForm_poleValueIndex (d D : ℕ) (z : StandardCoeff (d + 1) D) :
    standardToForm z (poleValueIndex d D) = z (poleValueIndex d D) := by
  simp [standardToForm]

@[simp]
theorem standardToForm_poleLinearIndex (d D : ℕ) (hD : 0 < D)
    (i : Fin d) (z : StandardCoeff (d + 1) D) :
    standardToForm z (poleLinearIndex d D hD i) =
      Real.sqrt D * z (poleLinearIndex d D hD i) := by
  simp [standardToForm]

end Kostlan
end AverageCase
end OptimalConvergenceRates

end
