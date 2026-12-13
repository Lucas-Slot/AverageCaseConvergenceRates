import OptimalConvergenceRates.AverageCase.UpperBounds.ProjectedFactorSeminormReduction

/-!
# Finite factor vectors and ambient rotation words

This module identifies vector-valued rotation derivatives with the Euclidean vector of the
componentwise scalar derivatives.
-/

open Finset MvPolynomial Set
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan QuarticConvergence SphereBallTransfers

/-- A finite family is `C^q` as a Euclidean vector exactly as needed by the ambient-jet
comparison. -/
theorem contDiff_finiteEuclideanVector {n N q : ℕ}
    (g : Fin N → (Fin n → ℝ) → ℝ) (hg : ∀ i, ContDiff ℝ q (g i)) :
    ContDiff ℝ q (finiteEuclideanVector (fun i x ↦ g i x)) := by
  unfold finiteEuclideanVector
  apply ContDiff.continuousLinearMap_comp
    ((EuclideanSpace.equiv (Fin N) ℝ).symm :
      (Fin N → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N))
  rw [contDiff_pi]
  exact hg

/-- One vector-valued rotation derivative is the Euclidean vector of the scalar component
derivatives. -/
theorem spherePlaneRotationVectorValue_finiteEuclideanVector {n N : ℕ}
    (plane : SphereRotationPlane n) (g : Fin N → (Fin n → ℝ) → ℝ)
    (hg : ∀ i, ContDiff ℝ 1 (g i)) (x : Fin n → ℝ) :
    spherePlaneRotationVectorValue
        (finiteEuclideanVector (fun i y ↦ g i y)) plane x =
      finiteEuclideanVector
        (fun i y ↦ spherePlaneRotationValue (g i) plane y) x := by
  let F : (Fin n → ℝ) → EuclideanSpace ℝ (Fin N) :=
    finiteEuclideanVector (fun i y ↦ g i y)
  have hF : ContDiff ℝ 1 F := contDiff_finiteEuclideanVector g hg
  apply (EuclideanSpace.equiv (Fin N) ℝ).injective
  funext i
  change (spherePlaneRotationVectorValue F plane x) i =
    spherePlaneRotationValue (g i) plane x
  have hcomp : (fun y ↦ g i y) = (EuclideanSpace.proj i) ∘ F := by
    funext y
    simp [F, finiteEuclideanVector_apply]
  unfold spherePlaneRotationVectorValue spherePlaneRotationValue
  rw [show g i = (EuclideanSpace.proj i) ∘ F by exact hcomp,
    fderiv_comp x (EuclideanSpace.proj i).differentiableAt
      ((hF.differentiable (by norm_num)).differentiableAt)]
  let p : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hproj : fderiv ℝ (fun v ↦ p v) (F x) = p := p.hasFDerivAt.fderiv
  rw [hproj]
  rfl

/-- Every ordered vector rotation word is computed componentwise. -/
theorem spherePlaneRotationWordVectorValue_finiteEuclideanVector {n N : ℕ}
    (word : List (SphereRotationPlane n))
    (g : Fin N → (Fin n → ℝ) → ℝ)
    (hg : ∀ i, ContDiff ℝ word.length (g i)) (x : Fin n → ℝ) :
    spherePlaneRotationWordVectorValue word
        (finiteEuclideanVector (fun i y ↦ g i y)) x =
      finiteEuclideanVector
        (fun i y ↦ spherePlaneRotationWordValue word (g i) y) x := by
  induction word generalizing g x with
  | nil => rfl
  | cons plane word ih =>
      have htail (i : Fin N) :
          ContDiff ℝ 1 (spherePlaneRotationWordValue word (g i)) := by
        apply contDiff_spherePlaneRotationWordValue word
        simpa only [List.length_cons, Nat.cast_add, Nat.cast_one, add_comm] using hg i
      have heq : spherePlaneRotationWordVectorValue word
          (finiteEuclideanVector (fun i y ↦ g i y)) =
          finiteEuclideanVector
            (fun i y ↦ spherePlaneRotationWordValue word (g i) y) := by
        funext y
        exact ih g (fun i ↦ (hg i).of_le (by simp)) y
      simp only [spherePlaneRotationWordVectorValue, spherePlaneRotationWordValue]
      rw [heq]
      exact spherePlaneRotationVectorValue_finiteEuclideanVector plane _ htail x

end UpperBounds
end AverageCase
end OptimalConvergenceRates
