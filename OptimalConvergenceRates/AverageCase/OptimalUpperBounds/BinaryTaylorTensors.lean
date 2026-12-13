import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.BinaryJetTranslation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Data.Nat.Choose.Basic

/-! The factorial-normalized real Fréchet tensor of a binary monomial at
a displaced center is its actual entry in the polynomial translation matrix. -/

noncomputable section
open Finset Polynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def binaryTensor (l : List (Fin 2)) (f : (Fin 2 → ℝ) → ℝ) (p : Fin 2 → ℝ) : ℝ :=
  iteratedFDeriv ℝ l.length f p (fun i ↦ Pi.single (l.get i) 1)

theorem binaryTensor_cons (i : Fin 2) (l : List (Fin 2)) {f : (Fin 2 → ℝ) → ℝ}
    (hf : ContDiff ℝ ⊤ f) (p : Fin 2 → ℝ) :
    binaryTensor (i::l) f p = fderiv ℝ (binaryTensor l f) p (Pi.single i 1) := by
  let v (k : Fin (l.length+1)) : Fin 2 → ℝ := Pi.single ((i::l).get k) 1
  have hd := (hf.contDiffAt (x := p)).differentiableAt_iteratedFDeriv (m := l.length) (by simp)
  exact hd.iteratedFDeriv_succ_apply_left' (m := v)

private theorem monomial_axis (c : ℝ) (a b : ℕ) (p : Fin 2 → ℝ) (i : Fin 2) :
    fderiv ℝ (fun z : Fin 2 → ℝ ↦ c*z 0^a*z 1^b) p (Pi.single i 1) =
      c*(a:ℝ)*p 0^(a-1)*(Pi.single i (1:ℝ) : Fin 2 → ℝ) 0*p 1^b +
      c*p 0^a*(b:ℝ)*p 1^(b-1)*(Pi.single i (1:ℝ) : Fin 2 → ℝ) 1 := by
  let e (j : Fin 2) := (ContinuousLinearMap.proj j : (Fin 2 → ℝ) →L[ℝ] ℝ)
  have he (j : Fin 2) : HasFDerivAt (fun z : Fin 2 → ℝ ↦ z j) (e j) p := (e j).hasFDerivAt
  have H := (((he 0).pow a).const_mul c).mul ((he 1).pow b)
  change HasFDerivAt (fun z : Fin 2 → ℝ ↦ c*z 0^a*z 1^b) _ p at H
  rw [H.fderiv]
  simp [e,smul_eq_mul]
  <;> ring

def binaryRowAxes (u v : ℕ) : List (Fin 2) := List.replicate u 0 ++ List.replicate v 1

theorem binaryTensor_monomial (a b u v : ℕ) (p : Fin 2 → ℝ) :
    binaryTensor (binaryRowAxes u v) (fun z ↦ z 0^a*z 1^b) p =
      (a.descFactorial u : ℝ)*(b.descFactorial v : ℕ)*p 0^(a-u)*p 1^(b-v) := by
  let f (z : Fin 2 → ℝ) := z 0^a*z 1^b
  have hf : ContDiff ℝ ⊤ f := by dsimp [f]; fun_prop
  induction u generalizing p with
  | zero =>
    induction v generalizing p with
    | zero =>
      calc _ = p 0^a*p 1^b := rfl
           _ = _ := by simp
    | succ v ih =>
      rw [show binaryRowAxes 0 (v+1) = 1::binaryRowAxes 0 v by simp [binaryRowAxes,List.replicate_succ],
        binaryTensor_cons _ _ hf]
      rw [funext ih]
      rw [monomial_axis]
      simp [Nat.descFactorial_succ,Pi.single_apply,Nat.sub_sub]
      <;> ring <;> simp
  | succ u ih =>
    rw [show binaryRowAxes (u+1) v = 0::binaryRowAxes u v by simp [binaryRowAxes,List.replicate_succ],
      binaryTensor_cons _ _ hf]
    rw [funext ih,monomial_axis]
    simp [Nat.descFactorial_succ,Pi.single_apply,Nat.sub_sub]
    <;> ring <;> simp

def binaryMonomial (i : Fin 12) (z : Fin 2 → ℝ) := z 0^(binaryJetPowers i).1*z 1^(binaryJetPowers i).2

def binaryTaylorRow (i : Fin 12) (f : (Fin 2 → ℝ) → ℝ) (p : Fin 2 → ℝ) : ℝ :=
  let u := (binaryJetPowers i).1
  let v := (binaryJetPowers i).2
  binaryTensor (binaryRowAxes u v) f p / ((u.factorial : ℝ)*v.factorial)

theorem binaryTaylorRow_monomial (i j : Fin 12) (p : Fin 2 → ℝ) :
    binaryTaylorRow i (binaryMonomial j) p = binaryJetTranslation p i j := by
  change binaryTensor (binaryRowAxes (binaryJetPowers i).1 (binaryJetPowers i).2)
    (fun z : Fin 2 → ℝ ↦ z 0^(binaryJetPowers j).1*z 1^(binaryJetPowers j).2) p / _ = _
  rw [binaryTensor_monomial (binaryJetPowers j).1 (binaryJetPowers j).2 (binaryJetPowers i).1 (binaryJetPowers i).2 p]
  simp only [binaryJetTranslation,coeff_X_add_C_pow,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  field_simp
  <;> ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
