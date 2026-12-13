import OptimalConvergenceRates.AverageCase.UpperBounds.ConditionedFactorApproximation
import OptimalConvergenceRates.AverageCase.UpperBounds.IteratedKernelProjectionBounds

/-!
# From scalar projected kernel estimates to conditioned factor approximation

This module packages the remaining scalar analytic estimate in the form naturally produced by
rotation-word bounds. The established linearity and scalarization lemmas then build the actual
finite vector of ambient kernel polynomials, prove its degree and norm bounds, and discharge
the concrete conditioned-factor approximation contract.
-/

open Finset MvPolynomial
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan QuarticConvergence SphereBallTransfers

/-- The remaining scalar-projection estimate for the twelve-step filter. The factor family is
continuous, represents the shifted nonnegative polynomial exactly, has a dimension-free
pointwise norm bound, and every unit projection has the required inverse-power residual. -/
def HasProjectedFactorKernelEstimateExponentFive (n D : ℕ) : Prop :=
  ∃ A t₀ M : ℝ, ∃ k₀ : ℕ,
    0 < A ∧ 0 < t₀ ∧ 0 < M ∧ 0 < k₀ ∧
    ∀ (hn : 0 < n) (G : Form n D) (t : ℝ),
      G.bwNorm = 1 → ¬ SmallCriticalHessian G t →
      0 < t → t < t₀ →
      ∃ (N : ℕ) (g : Fin N → C(sphereSet n, ℝ)),
        (∀ x : sphereSet n,
          MvPolynomial.eval x.1
              (G.toMvPolynomial - MvPolynomial.C (spherePolyMin G.toMvPolynomial)) =
            ∑ j, (g j x) ^ 2) ∧
        (∀ x : sphereSet n,
          ‖finiteEuclideanVector (fun j x ↦ g j x) x‖ ≤ M) ∧
        ∀ k : ℕ, k₀ ≤ k →
          ∀ a : EuclideanSpace ℝ (Fin N), ‖a‖ ≤ 1 →
            ∀ x : sphereSet n,
              |(projectContinuousFamily a g -
                booleanIterate
                  (sphereKernelContinuousLinearMap hn (n + 3) k
                    (sphereReferencePoint n hn))
                  12 (projectContinuousFamily a g)) x| ≤
                A / (t ^ 36 * (k : ℝ) ^ 24)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
-- The explicit twelve-step Boolean term needs extra elaboration heartbeats.
/-- Scalar projected estimates produce the actual finite polynomial factor approximation used
by the conditioned exponent-five certificate. -/
theorem hasConditionedFactorApproximationExponentFive_of_projectedKernelEstimate
    {n D : ℕ} (hn : 3 ≤ n) (h : HasProjectedFactorKernelEstimateExponentFive n D) :
    HasConditionedFactorApproximationExponentFive n D := by
  classical
  obtain ⟨A, t₀, M, k₀, hA, ht₀, hM, hk₀, hprojected⟩ := h
  let M' : ℝ := ((2 : ℝ) ^ 12 - 1) * M
  refine ⟨A, t₀, M', 2 * (n + 3), k₀, hA, ht₀, ?_, by omega, hk₀, ?_⟩
  · dsimp [M']
    positivity
  · intro G t k hunit hgood ht htupper hk
    have hnpos : 0 < n := by omega
    let base : sphereSet n := sphereReferencePoint n hnpos
    obtain ⟨N, g, hfactor, hgnorm, hprojection⟩ :=
      hprojected hnpos G t hunit hgood ht htupper
    let q : Fin N → MvPolynomial (Fin n) ℝ := fun j ↦
      iteratedKernelPolynomial (n + 3) k base 12 (g j)
    let g' : Fin N → (Fin n → ℝ) → ℝ := fun j x ↦
      if hx : x ∈ sphereSet n then g j ⟨x, hx⟩ else 0
    refine ⟨N, g', q, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      simpa [g', hx] using hfactor ⟨x, hx⟩
    · intro x hx
      calc
        ‖WithLp.toLp 2 (fun j ↦ g' j x)‖ ≤ M := by
          simpa [g', hx, finiteEuclideanVector] using hgnorm ⟨x, hx⟩
        _ ≤ M' := by
          dsimp [M']
          norm_num
          linarith
    · intro x hx
      let xs : sphereSet n := ⟨x, hx⟩
      have hiter :=
        norm_booleanIterate_normalizedSphereKernelOperator_family_le
          (by omega : 2 ≤ n) (n + 3) k base
          (fun j y ↦ g j y) (fun j ↦ (g j).continuous) hM.le hgnorm 12 xs
      have heq :
          WithLp.toLp 2 (fun j ↦ MvPolynomial.eval x (q j)) =
            finiteEuclideanVector
              (fun j y ↦
                booleanIterate (normalizedSphereKernelOperator (n + 3) k base)
                  12 (g j) y)
              xs := by
        ext j
        exact eval_iteratedKernelPolynomial_of_continuous hnpos (n + 3) k base
          12 (g j) (g j).continuous xs
      rw [heq]
      exact hiter
    · intro x hx
      let xs : sphereSet n := ⟨x, hx⟩
      have hresidual := norm_booleanResidual_continuousFamily_le_uniform
        (sphereKernelContinuousLinearMap hnpos (n + 3) k
          (sphereReferencePoint n hnpos)) 12 g
        (delta := A / (t ^ 36 * (k : ℝ) ^ 24)) (hprojection k hk) xs
      have heq :
          WithLp.toLp 2
              (fun j ↦ g j xs - MvPolynomial.eval x (q j)) =
            finiteEuclideanVector
              (fun j y ↦ (g j - booleanIterate
                (sphereKernelContinuousLinearMap hnpos (n + 3) k
                  (sphereReferencePoint n hnpos)) 12 (g j)) y) xs := by
        ext j
        rw [finiteEuclideanVector_apply]
        change g j xs - MvPolynomial.eval xs.1 (q j) =
          g j xs - booleanIterate
            (sphereKernelContinuousLinearMap hnpos (n + 3) k
              (sphereReferencePoint n hnpos)) 12 (g j) xs
        congr 1
        rw [booleanIterate_sphereKernelContinuousLinearMap_apply]
        exact eval_iteratedKernelPolynomial_of_continuous hnpos (n + 3) k base
          12 (g j) (g j).continuous xs
      have hg' : ∀ j, g' j x = g j xs := by
        intro j
        simp [g', hx]
        congr 1
      rw [show (fun j ↦ g' j x - MvPolynomial.eval x (q j)) =
        (fun j ↦ g j xs - MvPolynomial.eval x (q j)) by
          funext j
          rw [hg' j]]
      rw [heq]
      exact hresidual
    · intro j
      simpa only [Nat.mul_assoc] using
        iteratedKernelPolynomial_totalDegree_le (n + 3) k base 12 (g j)

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
