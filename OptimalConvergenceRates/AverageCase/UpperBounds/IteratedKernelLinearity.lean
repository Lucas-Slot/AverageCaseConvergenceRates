import OptimalConvergenceRates.AverageCase.UpperBounds.IteratedKernelVectorBounds
import OptimalConvergenceRates.AverageCase.UpperBounds.EuclideanScalarization

/-!
# Linear structure and scalarization for iterated sphere kernels

The normalized sphere kernel is a linear endomorphism of continuous functions. This makes
finite Boolean iteration commute with finite scalar projections and turns scalar residual
bounds into Euclidean residual bounds without a factor depending on the family cardinality.
-/

open Finset
open scoped InnerProductSpace

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open QuarticConvergence SphereBallTransfers

/-- The normalized sphere kernel as a linear endomorphism of continuous real functions. -/
def sphereKernelContinuousLinearMap {n : ℕ} (hn : 0 < n) (p k : ℕ)
    (base : sphereSet n) : C(sphereSet n, ℝ) →ₗ[ℝ] C(sphereSet n, ℝ) where
  toFun f := ⟨fun x ↦ normalizedSphereKernelOperator p k base f x, by
    simpa [normalizedSphereKernelOperator] using
      continuous_normalizedFunctionZonalKernelValue_of_continuous hn p k base f f.continuous⟩
  map_add' f g := by
    ext x
    exact normalizedFunctionZonalKernelValue_add hn p k base f g
      f.continuous g.continuous x.1
  map_smul' c f := by
    ext x
    change normalizedFunctionZonalKernelValue p k base (fun y ↦ c * f y) x.1 =
      c * normalizedFunctionZonalKernelValue p k base f x.1
    unfold normalizedFunctionZonalKernelValue
    rw [show (fun y : sphereSet n ↦ c * f y *
      MvPolynomial.eval x.1 (sphereDirichletZonalKernel p k y.1)) =
      fun y ↦ c * (f y *
        MvPolynomial.eval x.1 (sphereDirichletZonalKernel p k y.1)) by
          funext y
          ring]
    rw [MeasureTheory.integral_const_mul]
    ring

/-- Boolean iteration of a linear map preserves addition. -/
theorem booleanIterate_linear_add {R A : Type} [Semiring R] [AddCommGroup A] [Module R A]
    (K : A →ₗ[R] A) (m : ℕ) (f g : A) :
    booleanIterate K m (f + g) = booleanIterate K m f + booleanIterate K m g := by
  induction m with
  | zero => simp
  | succ m ih =>
      simp only [booleanIterate_succ, ih]
      rw [show f + g - (booleanIterate K m f + booleanIterate K m g) =
        (f - booleanIterate K m f) + (g - booleanIterate K m g) by abel, map_add]
      abel

/-- Boolean iteration of a linear map sends zero to zero. -/
theorem booleanIterate_zero_input {R A : Type} [Semiring R] [AddCommGroup A] [Module R A]
    (K : A →ₗ[R] A) (m : ℕ) : booleanIterate K m 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [booleanIterate_succ, ih]

/-- Boolean iteration commutes with finite sums for a linear kernel. -/
theorem booleanIterate_finset_sum {R A I : Type} [Semiring R] [AddCommGroup A]
    [Module R A] (K : A →ₗ[R] A) (m : ℕ) (s : Finset I) (f : I → A) :
    booleanIterate K m (∑ i ∈ s, f i) = ∑ i ∈ s, booleanIterate K m (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [booleanIterate_zero_input K]
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [booleanIterate_linear_add K, ih]

/-- Scalar projection of a finite family of continuous functions. -/
def projectContinuousFamily {X : Type} [TopologicalSpace X] {N : ℕ}
    (a : EuclideanSpace ℝ (Fin N)) (g : Fin N → C(X, ℝ)) : C(X, ℝ) :=
  ∑ j, (a j) • g j

/-- The scalar projection is the real inner product with the pointwise family vector. -/
theorem projectContinuousFamily_apply {X : Type} [TopologicalSpace X] {N : ℕ}
    (a : EuclideanSpace ℝ (Fin N)) (g : Fin N → C(X, ℝ)) (x : X) :
    projectContinuousFamily a g x =
      ⟪a, finiteEuclideanVector (fun j x ↦ g j x) x⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [projectContinuousFamily, dotProduct, mul_comm]

/-- Finite Boolean iteration commutes with every scalar projection of a finite family. -/
theorem booleanIterate_projectContinuousFamily {X : Type} [TopologicalSpace X] {N : ℕ}
    (K : C(X, ℝ) →ₗ[ℝ] C(X, ℝ)) (m : ℕ) (a : EuclideanSpace ℝ (Fin N))
    (g : Fin N → C(X, ℝ)) :
    booleanIterate K m (projectContinuousFamily a g) =
      projectContinuousFamily a (fun j ↦ booleanIterate K m (g j)) := by
  unfold projectContinuousFamily
  rw [booleanIterate_finset_sum K]
  apply Finset.sum_congr rfl
  intro j _hj
  exact booleanIterate_smul K m (a j) (g j)

/-- Projecting a coordinatewise Boolean residual equals filtering the scalar projection. -/
theorem projectContinuousFamily_booleanResidual {X : Type} [TopologicalSpace X] {N : ℕ}
    (K : C(X, ℝ) →ₗ[ℝ] C(X, ℝ)) (m : ℕ) (a : EuclideanSpace ℝ (Fin N))
    (g : Fin N → C(X, ℝ)) :
    projectContinuousFamily a (fun j ↦ g j - booleanIterate K m (g j)) =
      projectContinuousFamily a g - booleanIterate K m (projectContinuousFamily a g) := by
  rw [booleanIterate_projectContinuousFamily]
  simp only [projectContinuousFamily, smul_sub, Finset.sum_sub_distrib]

/-- Scalar residual bounds for every unit projection imply the same Euclidean residual bound,
independently of the number of functions. -/
theorem norm_booleanResidual_continuousFamily_le
    {X : Type} [TopologicalSpace X] {N : ℕ}
    (K : C(X, ℝ) →ₗ[ℝ] C(X, ℝ)) (m : ℕ) (g : Fin N → C(X, ℝ))
    (x : X) {delta : ℝ}
    (hprojection : ∀ a : EuclideanSpace ℝ (Fin N), ‖a‖ ≤ 1 →
      |(projectContinuousFamily a g -
        booleanIterate K m (projectContinuousFamily a g)) x| ≤ delta) :
    ‖finiteEuclideanVector
        (fun j x ↦ (g j - booleanIterate K m (g j)) x) x‖ ≤ delta := by
  apply norm_le_of_abs_real_inner_le
  intro a ha
  rw [← projectContinuousFamily_apply]
  rw [projectContinuousFamily_booleanResidual]
  exact hprojection a ha

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
