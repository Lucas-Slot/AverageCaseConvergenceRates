import OptimalConvergenceRates.AverageCase.UpperBounds.ConditionedCertificate
import OptimalConvergenceRates.AverageCase.UpperBounds.PowerAssembly

/-!
# Conditioned exponent-five certificate assembly

This module isolates the last analytic input on the deterministic side as an ordinary-SOS
approximation statement, then proves that the repository's degree-linear repair upgrades it to
the conditioned sphere-SOS certificate used by the expectation argument.
-/

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan QuarticConvergence SphereBallTransfers

/-- The precise approximation interface left after the quadratic-patch and Boolean-filter
analysis: on every good BW-unit form, ordinary SOS polynomials of root degree `O(k)`
approximate the centered objective with error `O(t⁻³⁶ k⁻²⁴)`. -/
def HasConditionedSOSApproximationExponentFive (n D : ℕ) : Prop :=
  ∃ C t₀ : ℝ, ∃ b k₀ : ℕ,
    0 < C ∧ 0 < t₀ ∧ 1 ≤ b ∧ 0 < k₀ ∧
    ∀ (G : Form n D) (t : ℝ),
      G.bwNorm = 1 → ¬ SmallCriticalHessian G t →
      0 < t → t < t₀ →
      HasPowerSOSApproximation
        (G.toMvPolynomial - MvPolynomial.C (spherePolyMin G.toMvPolynomial))
        (C / t ^ 36) 24 b k₀

/-- Degree-linear repair converts the concrete power-24 ordinary-SOS approximation into the
conditioned sphere-SOS certificate consumed by the averaging argument. -/
theorem hasConditionedCertificateExponentFive_of_sosApproximation
    {n D : ℕ} (hn : 3 ≤ n) (happrox : HasConditionedSOSApproximationExponentFive n D) :
    HasConditionedCertificateExponentFive n D := by
  obtain ⟨C, t₀, b, k₀, hC, ht₀, hb, hk₀, happrox⟩ := happrox
  obtain ⟨A, hA, hkernel⟩ := spherePolynomialKernelRepair hn
  have hrepair : HasDegreeLinearRepair (n := n) A :=
    hasDegreeLinearRepair_of_spherePolynomialKernels (by omega)
      (sphereRestrictionKernelPrincipal_of_three_le hn) hkernel
  let s₀ := (2 * A * b) * max k₀ (max D 1)
  let C' := 2 * C * (((2 * (2 * A * b) : ℕ) : ℝ) ^ 24)
  have hs₀ : 0 < s₀ := by
    dsimp [s₀]
    positivity
  have hC' : 0 < C' := by
    dsimp [C']
    positivity
  refine ⟨C', t₀, s₀, hC', ht₀, hs₀, ?_⟩
  intro G t s hunit hgood ht htupper hs
  let F := G.toMvPolynomial - MvPolynomial.C (spherePolyMin G.toMvPolynomial)
  have hFdeg : F.totalDegree ≤ D := by
    exact (MvPolynomial.totalDegree_sub _ _).trans <| max_le
      G.toMvPolynomial_totalDegree_le (by simp)
  have hs' : (2 * A * b) * max k₀ (max D 1) ≤ s := by
    simpa only [s₀] using hs
  have hpower := happrox G t hunit hgood ht htupper
  have hcert := assemblePowerCertificateAtArbitraryOrder hA hb
    (div_nonneg hC.le (pow_nonneg ht.le 36)) hFdeg hs' hpower hrepair
  have herr := sphereSOSError_le_of_certificate G.toMvPolynomial
    (2 * (C / t ^ 36) * (((2 * (2 * A * b) : ℕ) : ℝ) ^ 24) /
      (s : ℝ) ^ 24)
    (sphereSet_nonempty (by omega)) (by
      simpa only [F] using hcert)
  calc
    sphereSOSError G.toMvPolynomial s ≤
        2 * (C / t ^ 36) * (((2 * (2 * A * b) : ℕ) : ℝ) ^ 24) /
          (s : ℝ) ^ 24 := herr
    _ = C' / (t ^ 36 * (s : ℝ) ^ 24) := by
      dsimp [C']
      field_simp

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
