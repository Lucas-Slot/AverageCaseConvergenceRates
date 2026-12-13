import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalQuadraticCancellation
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-! Reducing a sum of four cubic squares divisible by the prepared quartic
to four quadratic squares. All coefficients are rational expressions in the
original data on the set where the leading scalar is nonzero. -/

noncomputable section

open Polynomial
open scoped Quaternion

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalSquareExtension

variable {K : Type*} [Field K]

def cubic (c : Fin 4 → K) : K[X] := C (c 3)*X^3+C (c 2)*X^2+C (c 1)*X+C (c 0)

def quartic (p : Fin 4 → K) : K[X] := X^4+cubic p

def cubicVector (r : Fin 4 → Fin 4 → K) : ℍ[K[X]] :=
  (Quaternion.equivTuple _).symm (fun i ↦ cubic (fun j ↦ r j i))

theorem cubicVector_normSq_sum (r : Fin 4 → Fin 4 → K) :
    Quaternion.normSq (cubicVector r) = ∑ i, (cubic (fun k ↦ r k i))^2 := by
  rw [Quaternion.normSq_def',Fin.sum_univ_four]
  rfl

def leading {ι : Type*} [Fintype ι] (r : Fin 4 → ι → K) := r 3 ⬝ᵥ r 3

def middle {ι : Type*} [Fintype ι] (p : Fin 4 → K) (r : Fin 4 → ι → K) :=
  2*(r 3 ⬝ᵥ r 2)-leading r*p 3

def constant {ι : Type*} [Fintype ι] (p : Fin 4 → K) (r : Fin 4 → ι → K) :=
  r 2 ⬝ᵥ r 2+2*(r 3 ⬝ᵥ r 1)-middle p r*p 3-leading r*p 2

theorem quartic_natDegree (p : Fin 4 → K) : (quartic p).natDegree = 4 := by
  rw [quartic,natDegree_add_eq_left_of_natDegree_lt,natDegree_X_pow]
  simpa only [cubic,natDegree_X_pow] using (natDegree_cubic_le (a:=p 3) (b:=p 2) (c:=p 1)
    (d:=p 0)).trans_lt (by decide : 3 < 4)

private theorem cubic_norm_formula (p : Fin 4 → K) (r : Fin 4 → Fin 4 → K) :
    ∃ c : Fin 4 → K, Quaternion.normSq (cubicVector r) -
      quartic p*(C (leading r)*X^2+C (middle p r)*X+C (constant p r)) = cubic c := by
  let a := leading r
  let b := middle p r
  let d := constant p r
  refine ⟨![r 0 ⬝ᵥ r 0-p 0*d,2*(r 1 ⬝ᵥ r 0)-p 1*d-p 0*b,
    r 1 ⬝ᵥ r 1+2*(r 2 ⬝ᵥ r 0)-p 2*d-p 1*b-p 0*a,
    2*(r 3 ⬝ᵥ r 0+r 2 ⬝ᵥ r 1)-p 3*d-p 2*b-p 1*a],?_⟩
  rw [Quaternion.normSq_def']
  change (cubic (fun j ↦ r j 0))^2 + (cubic (fun j ↦ r j 1))^2 +
    (cubic (fun j ↦ r j 2))^2 + (cubic (fun j ↦ r j 3))^2 - _ = _
  simp [cubic,quartic,a,b,d,constant,middle,leading,dotProduct,Fin.sum_univ_four,map_ofNat]
  ring

theorem cubic_norm_quotient {p : Fin 4 → K} {r : Fin 4 → Fin 4 → K}
    (hd : quartic p ∣ Quaternion.normSq (cubicVector r)) :
    Quaternion.normSq (cubicVector r) =
      quartic p*(C (leading r)*X^2+C (middle p r)*X+C (constant p r)) := by
  obtain ⟨c,he⟩ := cubic_norm_formula p r
  have hh : quartic p ∣ cubic c := he ▸ dvd_sub hd (dvd_mul_right _ _)
  apply sub_eq_zero.mp
  rw [he]
  apply eq_zero_of_dvd_of_natDegree_lt hh
  rw [quartic_natDegree]
  exact (natDegree_cubic_le (a:=c 3) (b:=c 2) (c:=c 1) (d:=c 0)).trans_lt (by decide)

def linearCoeff {ι : Type*} [Fintype ι] (p : Fin 4 → K) (r : Fin 4 → ι → K) := middle p r / leading r
def constantCoeff {ι : Type*} [Fintype ι] (p : Fin 4 → K) (r : Fin 4 → ι → K) := constant p r / leading r

def quotientZero {ι : Type*} [Fintype ι] (p : Fin 4 → K) (r : Fin 4 → ι → K) : ι → K :=
  r 2 - linearCoeff p r • r 3

def remainderOne {ι : Type*} [Fintype ι] (p : Fin 4 → K) (r : Fin 4 → ι → K) : ι → K :=
  r 1-constantCoeff p r • r 3-linearCoeff p r • quotientZero p r

def remainderZero {ι : Type*} [Fintype ι] (p : Fin 4 → K) (r : Fin 4 → ι → K) : ι → K :=
  r 0-constantCoeff p r • quotientZero p r

def scalar {ι : Type*} [Fintype ι] (p : Fin 4 → K) (r : Fin 4 → ι → K) : K :=
  (remainderOne p r ⬝ᵥ remainderOne p r)*leading r

def quadraticVector (p : Fin 4 → K) (r : Fin 4 → Fin 4 → K) : ℍ[K[X]] :=
  let q := (Quaternion.equivTuple K).symm
  let s := horizontalQuaternionLinear (q (r 3)) (q (quotientZero p r))
  let a := q (remainderOne p r)
  let v := horizontalQuaternionLinear a (q (remainderZero p r))
  s*star v+((C (Quaternion.normSq a) : K[X]) : ℍ[K[X]])

private theorem cubic_vector_division (p : Fin 4 → K) (r : Fin 4 → Fin 4 → K) :
    let q := (Quaternion.equivTuple K).symm
    let h : K[X] := X^2+C (linearCoeff p r)*X+C (constantCoeff p r)
    (h:ℍ[K[X]])*horizontalQuaternionLinear (q (r 3)) (q (quotientZero p r)) +
      horizontalQuaternionLinear (q (remainderOne p r)) (q (remainderZero p r)) = cubicVector r := by
  intro q h
  rw [Quaternion.coe_mul_eq_smul]
  ext1 <;> simp [q,h,Quaternion.equivTuple,QuaternionAlgebra.equivTuple,
    quotientZero,remainderOne,remainderZero,horizontalQuaternionLinear,cubicVector,cubic] <;> ring

/-- The four reduced coordinates square to a scalar multiple of the horizontal
quartic. The formula for each coordinate has degree at most two. -/
theorem quadraticVector_norm {p : Fin 4 → K} {r : Fin 4 → Fin 4 → K}
    (h : quartic p ∣ Quaternion.normSq (cubicVector r)) (h₃ : leading r ≠ 0) :
    Quaternion.normSq (quadraticVector p r) = C (scalar p r)*quartic p := by
  let q := (Quaternion.equivTuple K).symm
  have H := horizontal_quadratic_square_cancellation (u:=linearCoeff p r) (v:=constantCoeff p r)
    (c:=leading r) (P:=quartic p) (q (r 3)) (q (quotientZero p r))
    (q (remainderOne p r)) (q (remainderZero p r))
  have hs : Quaternion.normSq (q (remainderOne p r)) = remainderOne p r ⬝ᵥ remainderOne p r := by
    simp [q,Quaternion.equivTuple,QuaternionAlgebra.equivTuple,Quaternion.normSq_def',dotProduct,
      Fin.sum_univ_four,pow_two]
  have hw : (X^2+C (linearCoeff p r)*X+C (constantCoeff p r))*C (leading r) =
      C (leading r)*X^2+C (middle p r)*X+C (constant p r) := by
    rw [add_mul,add_mul,mul_right_comm (C (linearCoeff p r)),← C_mul,← C_mul]
    rw [linearCoeff,constantCoeff,div_mul_cancel₀ _ h₃,div_mul_cancel₀ _ h₃]
    ring
  change Quaternion.normSq _ = C ((remainderOne p r ⬝ᵥ remainderOne p r)*leading r)*quartic p
  rw [← hs]
  apply H
  rw [cubic_vector_division,cubic_norm_quotient h,hw,mul_comm]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalSquareExtension
