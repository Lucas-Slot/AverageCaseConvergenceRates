import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Tactic

/-! Quadratic cancellation for the cubic remainders of four local square
factors. The output factors have degree at most two in the horizontal variable. -/

noncomputable section

open Polynomial
open scoped Quaternion

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private theorem quaternion_remainder_dvd {R : Type*} [CommRing R] {h : R} {s v : ℍ[R]}
    (hh : h ∣ Quaternion.normSq ((h:ℍ[R])*s+v)) : h ∣ Quaternion.normSq v := by
  obtain ⟨k,hk⟩ := hh
  refine ⟨k-h*Quaternion.normSq s-2*(s*star v).re,?_⟩
  rw [Quaternion.normSq_add,map_mul,Quaternion.normSq_coe,mul_assoc,
    Quaternion.coe_mul_eq_smul,Quaternion.re_smul,smul_eq_mul] at hk
  linear_combination hk

private theorem quaternion_square_cancel {R : Type*} [CommRing R] [IsDomain R]
    {h c d p : R} {s v : ℍ[R]} (hh : h ≠ 0) (hv : Quaternion.normSq v = h*d)
    (hp : Quaternion.normSq ((h:ℍ[R])*s+v) = h*c*p) :
    Quaternion.normSq (s*star v+(d:ℍ[R])) = d*c*p := by
  have he : ((h:ℍ[R])*s+v)*star v = (h:ℍ[R])*(s*star v+(d:ℍ[R])) := by
    rw [add_mul,mul_assoc,Quaternion.self_mul_star,hv,Quaternion.coe_mul,mul_add]
  have H := congrArg Quaternion.normSq he
  simp only [map_mul,Quaternion.normSq_star,Quaternion.normSq_coe,hp,hv] at H
  apply mul_left_cancel₀ (pow_ne_zero 2 hh)
  rw [← H]
  ring

variable {K : Type*} [Field K]

/-- A linear polynomial in each of four square coordinates. -/
def horizontalQuaternionLinear (a b : ℍ[K]) : ℍ[K[X]] :=
  ⟨C a.re*X+C b.re, C a.imI*X+C b.imI, C a.imJ*X+C b.imJ, C a.imK*X+C b.imK⟩

private theorem horizontal_linear_remainder_norm {a b : ℍ[K]} {u v : K}
    (hd : X^2+C u*X+C v ∣ Quaternion.normSq (horizontalQuaternionLinear a b)) :
    Quaternion.normSq (horizontalQuaternionLinear a b) =
      (X^2+C u*X+C v)*C (Quaternion.normSq a) := by
  let h : K[X] := X^2+C u*X+C v
  let d := Quaternion.normSq a
  let l := 2*(a.re*b.re+a.imI*b.imI+a.imJ*b.imJ+a.imK*b.imK)-u*d
  let k := Quaternion.normSq b-v*d
  have he : Quaternion.normSq (horizontalQuaternionLinear a b)-h*C d = C l*X+C k := by
    simp [h,d,l,k,horizontalQuaternionLinear,Quaternion.normSq_def',map_ofNat]
    ring
  have hdiv : h ∣ C l*X+C k := he ▸ dvd_sub hd (dvd_mul_right h _)
  have hdeg : h.natDegree = 2 := by
    simpa [h] using Polynomial.natDegree_quadratic (b:=u) (c:=v) (one_ne_zero : (1:K) ≠ 0)
  apply sub_eq_zero.mp
  rw [he]
  apply Polynomial.eq_zero_of_dvd_of_natDegree_lt hdiv
  rw [hdeg]
  exact (Polynomial.natDegree_linear_le (a:=l) (b:=k)).trans_lt (by decide)

/-- If a monic quadratic divides the scalar sum of four cubic squares, dividing
the four cubics by that quadratic leaves a linear vector. Multiplying the
quotient by its conjugate and adding its leading squared norm gives four
quadratic squares of the remaining polynomial, up to a scalar factor. -/
theorem horizontal_quadratic_square_cancellation {u v c : K} {P : K[X]}
    (s t a b : ℍ[K]) :
    let h : K[X] := X^2+C u*X+C v
    let quotient := horizontalQuaternionLinear s t
    let remainder := horizontalQuaternionLinear a b
    let d := Quaternion.normSq a
    Quaternion.normSq ((h:ℍ[K[X]])*quotient+remainder) = h*C c*P →
      Quaternion.normSq (quotient*star remainder+((C d : K[X]):ℍ[K[X]])) = C (d*c)*P := by
  intro h quotient remainder d hp
  have hh : h ≠ 0 := by
    have H : h.natDegree = 2 := by
      simpa [h] using Polynomial.natDegree_quadratic (b:=u) (c:=v) (one_ne_zero : (1:K) ≠ 0)
    intro he
    simp [he] at H
  have hdiv : h ∣ Quaternion.normSq ((h:ℍ[K[X]])*quotient+remainder) :=
    ⟨C c*P,by rw [hp,mul_assoc]⟩
  have hv := horizontal_linear_remainder_norm (quaternion_remainder_dvd hdiv)
  rw [map_mul]
  exact quaternion_square_cancel hh hv hp

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
