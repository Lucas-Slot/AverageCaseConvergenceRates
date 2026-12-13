import OptimalConvergenceRates.AverageCase.SphereGap
import OptimalConvergenceRates.AverageCase.UpperBounds.ScaledCalculus

/-!
# Scale-preserving quadratic patches

Finite derivative budgets for local quadratic patches around nondegenerate sphere minima.
-/

open MvPolynomial

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan QuarticConvergence SphereBallTransfers

/-- A finite scalar factorization on the sphere. The factor type is existential and its
cardinality is deliberately absent from the quantitative bounds. -/
def HasFiniteSphereFactorization {n : ℕ} (F : MvPolynomial (Fin n) ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (g : J → (Fin n → ℝ) → ℝ),
    ∀ x, x ∈ sphereSet n → MvPolynomial.eval x F = ∑ j, (g j x) ^ 2

/-- Deterministic factor contract on the complement of the small-Hessian event.  The final
factor vector has one derivative budget `t⁻³ᵐ` valid simultaneously through order `2m`; this
accounts for the exterior square-root coordinate as well as the local quadratic factors. -/
def HasQuadraticPatchFactors (n D m : ℕ) : Prop :=
  ∃ A t₀ : ℝ, 0 < A ∧ 0 < t₀ ∧
    ∀ (G : Form n D) (t : ℝ), GoodAtScale G t → 0 < t → t < t₀ →
      ∃ derivativeNorm : ℕ → ℝ,
        HasFiniteSphereFactorization
          (G.toMvPolynomial - MvPolynomial.C (spherePolyMin G.toMvPolynomial)) ∧
        HasUniformScaleDerivativeBounds (2 * m) (3 * m) t A derivativeNorm

/-- The curvature-power-36 specialization consumed by the twelve-step kernel filter. -/
def HasQuadraticPatchFactorsTwentyFour (n D : ℕ) : Prop :=
  ∃ A t₀ : ℝ, 0 < A ∧ 0 < t₀ ∧
    ∀ (G : Form n D) (t : ℝ), GoodAtScale G t → 0 < t → t < t₀ →
      ∃ derivativeNorm : ℕ → ℝ,
        HasFiniteSphereFactorization
          (G.toMvPolynomial - MvPolynomial.C (spherePolyMin G.toMvPolynomial)) ∧
        derivativeNorm 24 ≤ A / t ^ 36

theorem HasQuadraticPatchFactors.toTwentyFour {n D : ℕ}
    (h : HasQuadraticPatchFactors n D 12) :
    HasQuadraticPatchFactorsTwentyFour n D := by
  obtain ⟨A, t₀, hA, ht₀, hfactors⟩ := h
  refine ⟨A, t₀, hA, ht₀, ?_⟩
  intro G t hgood ht htupper
  obtain ⟨derivativeNorm, hfactor, hscaled⟩ :=
    hfactors G t hgood ht htupper
  exact ⟨derivativeNorm, hfactor,
    hscaled.order_twentyFour_le ht⟩

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
