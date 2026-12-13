import OptimalConvergenceRates.AverageCase.Defs
import OptimalConvergenceRates.QuarticConvergence.Sphere.ChoiLamComparison
/-! The coefficient vector of the lifted Choi--Lam quartic. -/

open MvPolynomial Finset
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase

/-- The exponent `(4,0,0,0,0)`. -/
def idx40000 : QuarticMonomialIndex :=
  ⟨![4, 0, 0, 0, 0], by decide⟩

/-- The exponent `(0,2,2,0,0)`. -/
def idx02200 : QuarticMonomialIndex :=
  ⟨![0, 2, 2, 0, 0], by decide⟩

/-- The exponent `(0,0,2,2,0)`. -/
def idx00220 : QuarticMonomialIndex :=
  ⟨![0, 0, 2, 2, 0], by decide⟩

/-- The exponent `(0,2,0,2,0)`. -/
def idx02020 : QuarticMonomialIndex :=
  ⟨![0, 2, 0, 2, 0], by decide⟩

/-- The exponent `(1,1,1,1,0)`. -/
def idx11110 : QuarticMonomialIndex :=
  ⟨![1, 1, 1, 1, 0], by decide⟩

/-- Ordinary monomial coefficients of the five-variable lifted Choi--Lam quartic. -/
def choiLamCenter : QuarticForm5 := fun a ↦
  if a = idx40000 then 1
  else if a = idx02200 then 1
  else if a = idx00220 then 1
  else if a = idx02020 then 1
  else if a = idx11110 then -4
  else 0

@[simp] theorem quarticMonomial_idx40000 :
    quarticMonomial idx40000 = X (0 : Fin 5) ^ 4 := by
  simp [quarticMonomial, Kostlan.monomial, idx40000, Fin.prod_univ_five]

@[simp] theorem quarticMonomial_idx02200 :
    quarticMonomial idx02200 = X (1 : Fin 5) ^ 2 * X (2 : Fin 5) ^ 2 := by
  simp [quarticMonomial, Kostlan.monomial, idx02200, Fin.prod_univ_five]

@[simp] theorem quarticMonomial_idx00220 :
    quarticMonomial idx00220 = X (2 : Fin 5) ^ 2 * X (3 : Fin 5) ^ 2 := by
  simp [quarticMonomial, Kostlan.monomial, idx00220, Fin.prod_univ_five]

@[simp] theorem quarticMonomial_idx02020 :
    quarticMonomial idx02020 = X (3 : Fin 5) ^ 2 * X (1 : Fin 5) ^ 2 := by
  simp [quarticMonomial, Kostlan.monomial, idx02020, Fin.prod_univ_five]
  ring

@[simp] theorem quarticMonomial_idx11110 :
    quarticMonomial idx11110 =
      X (0 : Fin 5) * X (1 : Fin 5) * X (2 : Fin 5) * X (3 : Fin 5) := by
  simp [quarticMonomial, Kostlan.monomial, idx11110, Fin.prod_univ_five]

/-- The concrete coefficient center converts exactly to the repository's lifted Choi--Lam form. -/
theorem choiLamCenter_toMvPolynomial :
    choiLamCenter.toMvPolynomial = SphereBallTransfers.choiLamSphereQuartic := by
  classical
  have hcenter (x : QuarticMonomialIndex) :
      choiLamCenter x =
        (if x = idx40000 then 1 else 0) +
        (if x = idx02200 then 1 else 0) +
        (if x = idx00220 then 1 else 0) +
        (if x = idx02020 then 1 else 0) +
        (if x = idx11110 then -4 else 0) := by
    unfold choiLamCenter
    split_ifs <;> simp_all [idx40000, idx02200, idx00220, idx02020, idx11110]
  change (∑ a : QuarticMonomialIndex, C (choiLamCenter a) * quarticMonomial a) = _
  simp_rw [hcenter, map_add, add_mul, Finset.sum_add_distrib]
  simp_rw [apply_ite (fun x : ℝ ↦ (C x : MvPolynomial (Fin 5) ℝ))]
  simp_rw [ite_mul]
  simp [
    SphereBallTransfers.choiLamSphereQuartic,
    SphereBallTransfers.xIndexInSphere, choiLamQuartic, map_ofNat]
  ring_nf

theorem abs_choiLamCenter_le_four (a : QuarticMonomialIndex) :
    |choiLamCenter a| ≤ 4 := by
  simp only [choiLamCenter]
  split_ifs <;> norm_num

@[simp] theorem choiLamCenter_idx40000 : choiLamCenter idx40000 = 1 := by
  simp [choiLamCenter]

end AverageCase
end OptimalConvergenceRates

end
