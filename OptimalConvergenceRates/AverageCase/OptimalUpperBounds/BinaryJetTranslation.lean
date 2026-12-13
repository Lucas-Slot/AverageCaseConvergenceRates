import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FlagBoxes
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Instances.Matrix

/-! Translation acts on the twelve binary Taylor slots of degrees two
through four by a unit upper triangular matrix. The entries are the
actual coefficients of the shifted bivariate polynomial. -/

noncomputable section
open Finset Polynomial Matrix
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def binaryJetPowers (i : Fin 12) : ℕ × ℕ :=
  if i.val < 3 then (2-i.val,i.val)
  else if i.val < 7 then (6-i.val,i.val-3)
  else (11-i.val,i.val-7)

def binaryJetTranslation (p : Fin 2 → ℝ) : Matrix (Fin 12) (Fin 12) ℝ :=
  fun i j ↦ (((X+C (p 0))^(binaryJetPowers j).1).coeff (binaryJetPowers i).1) *
    (((X+C (p 1))^(binaryJetPowers j).2).coeff (binaryJetPowers i).2)

def translatedBinaryJet (p : Fin 2 → ℝ) (q : Fin 12 → ℝ) : Polynomial (Polynomial ℝ) :=
  ∑ j, C ((C (q j))*((X+C (p 1))^(binaryJetPowers j).2)) *
    (Polynomial.map (C : ℝ →+* Polynomial ℝ) ((X+C (p 0))^(binaryJetPowers j).1))

theorem translatedBinaryJet_coeff (p : Fin 2 → ℝ) (q : Fin 12 → ℝ) (i : Fin 12) :
    ((translatedBinaryJet p q).coeff (binaryJetPowers i).1).coeff (binaryJetPowers i).2 =
      (binaryJetTranslation p).mulVec q i := by
  simp only [translatedBinaryJet,finsetSum_coeff,coeff_C_mul,coeff_map,coeff_mul_C,binaryJetTranslation,
    Matrix.mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem binaryJetTranslation_det (p : Fin 2 → ℝ) : (binaryJetTranslation p).det = 1 := by
  have H : (binaryJetTranslation p).IsUpperTriangular := by
    intro i j h
    have H' : (binaryJetPowers j).1 < (binaryJetPowers i).1 ∨ (binaryJetPowers j).2 < (binaryJetPowers i).2 := by
      have hi := i.isLt
      have hj := j.isLt
      change j.val < i.val at h
      unfold binaryJetPowers
      split_ifs <;> simp only [Prod.fst,Prod.snd] <;> omega
    rcases H' with h₁|h₂
    · simp [binaryJetTranslation,coeff_X_add_C_pow,Nat.choose_eq_zero_of_lt h₁]
    · simp [binaryJetTranslation,coeff_X_add_C_pow,Nat.choose_eq_zero_of_lt h₂]
  rw [Matrix.det_of_isUpperTriangular H]
  simp [binaryJetTranslation,coeff_X_add_C_pow]

theorem continuous_binaryJetTranslation : Continuous binaryJetTranslation := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simp only [binaryJetTranslation,coeff_X_add_C_pow]
  fun_prop

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
