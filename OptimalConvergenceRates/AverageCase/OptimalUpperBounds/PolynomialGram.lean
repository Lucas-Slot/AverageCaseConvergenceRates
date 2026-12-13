import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Roots

/-! Hermitian Gram polynomials and constant orthogonal projections of polynomial columns. -/

noncomputable section

open Finset Polynomial
open scoped InnerProductSpace ComplexConjugate
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PolynomialGram

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Column (ι : Type*) := ι → ℂ[X]

def atPoint (v : Column ι) (z : ℂ) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun i ↦ (v i).eval z

def gram (u v : Column ι) : ℂ[X] := ∑ i, (u i).map (starRingEnd ℂ) * v i

theorem eval_gram (u v : Column ι) (z : ℂ) :
    (gram u v).eval z = ⟪atPoint u (conj z), atPoint v z⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [gram, eval_finsetSum, eval_mul, dotProduct, Pi.star_apply]
  apply sum_congr rfl
  intro i _
  have h := eval_map_apply (p := u i) (starRingEnd ℂ) (conj z)
  simpa [atPoint, mul_comm] using congrArg (· * (v i).eval z) h

def applyLinear (L : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι)
    (v : Column ι) (i : ι) : ℂ[X] :=
  ∑ j, C ((L (EuclideanSpace.single j 1)) i) * v j

theorem atPoint_applyLinear (L : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι)
    (v : Column ι) (z : ℂ) : atPoint (applyLinear L v) z = L (atPoint v z) := by
  have he : atPoint v z = ∑ j, (v j).eval z • EuclideanSpace.single j 1 := by
    ext i
    simp [atPoint, Pi.single_apply]
  rw [he, map_sum]
  ext i
  simp [atPoint, applyLinear, eval_finsetSum, mul_comm]

theorem gram_split (K : Submodule ℂ (EuclideanSpace ℂ ι)) (u v : Column ι) :
    gram u v = gram (applyLinear K.starProjection.toLinearMap u)
        (applyLinear K.starProjection.toLinearMap v) +
      gram (applyLinear Kᗮ.starProjection.toLinearMap u) (applyLinear Kᗮ.starProjection.toLinearMap v) := by
  apply Polynomial.funext
  intro z
  rw [eval_add, eval_gram, eval_gram, eval_gram]
  simp only [atPoint_applyLinear, ContinuousLinearMap.coe_coe]
  let a := atPoint u (conj z)
  let b := atPoint v z
  change ⟪a,b⟫_ℂ = _
  have h (x : EuclideanSpace ℂ ι) : K.starProjection x + Kᗮ.starProjection x = x := by
    exact K.starProjection_add_starProjection_orthogonal x
  have hcross (x y : EuclideanSpace ℂ ι) : ⟪K.starProjection x,Kᗮ.starProjection y⟫_ℂ = 0 :=
    (Kᗮ.orthogonalProjectionOnto y).property _ (K.orthogonalProjectionOnto x).property
  calc ⟪a,b⟫_ℂ = ⟪K.starProjection a+Kᗮ.starProjection a, K.starProjection b+Kᗮ.starProjection b⟫_ℂ :=
         by rw [h,h]
       _ = _ := by
         rw [inner_add_left, inner_add_right, inner_add_right, hcross, inner_eq_zero_symm.mpr (hcross b a)]
         simp [a,b]

theorem gram_scale (l : ℂ[X]) (u v : Column ι) :
    gram (fun i ↦ l*u i) (fun i ↦ l*v i) = (l.map (starRingEnd ℂ) * l) * gram u v := by
  simp only [gram, Polynomial.map_mul, mul_sum]
  apply sum_congr rfl
  intro i _
  ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PolynomialGram
