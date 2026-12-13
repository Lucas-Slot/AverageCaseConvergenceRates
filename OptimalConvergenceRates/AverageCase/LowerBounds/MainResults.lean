import OptimalConvergenceRates.AverageCase.LowerBounds.NormalizedExpectation

/-!
Public average-case lower bounds for the sphere SOS hierarchy.

The first law is the product of the 70 independent Kostlan coefficient Gaussians. The second is
its pushforward by Bombieri--Weyl normalization. Both conclusions use Mathlib's expectation
notation for the actual probability law appearing in the theorem.
-/

open MeasureTheory
open scoped ProbabilityTheory

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase

/-- For a quartic drawn from the concrete Kostlan product distribution, the expected sphere SOS
error cannot decay faster than a positive multiple of `(s+1)⁻²⁸⁴`. -/
theorem kostlanQuartic_meanGap_lower :
    ∃ (c : ℝ) (s₀ : ℕ), 0 < c ∧ ∀ s, s₀ ≤ s →
      Integrable (fun G : QuarticForm5 ↦ sphereSOSError G.toMvPolynomial s)
        kostlanQuarticLaw ∧
      c / ((s : ℝ) + 1) ^ 284 ≤
        kostlanQuarticLaw[fun G : QuarticForm5 ↦ sphereSOSError G.toMvPolynomial s] := by
  obtain ⟨k₀, K, hrepair⟩ := exists_fixedOrderRepair
  refine ⟨kostlanExpectationLowerConstant K, k₀,
    kostlanExpectationLowerConstant_pos hrepair, ?_⟩
  intro s hs
  exact ⟨integrable_sphereSOSError_kostlan hrepair hs,
    kostlan_expectation_lower_of_repair hrepair hs⟩

/-- For a quartic drawn from the Bombieri--Weyl-normalized Kostlan distribution, the expected
sphere SOS error has the same polynomial lower-bound exponent `284`. -/
theorem normalizedKostlanQuartic_meanGap_lower :
    ∃ (c : ℝ) (s₀ : ℕ), 0 < c ∧ ∀ s, s₀ ≤ s →
      Integrable (fun U : QuarticForm5 ↦ sphereSOSError U.toMvPolynomial s)
        normalizedKostlanQuarticLaw ∧
      c / ((s : ℝ) + 1) ^ 284 ≤
        normalizedKostlanQuarticLaw[
          fun U : QuarticForm5 ↦ sphereSOSError U.toMvPolynomial s] := by
  obtain ⟨k₀, K, hrepair⟩ := exists_fixedOrderRepair
  refine ⟨normalizedKostlanExpectationLowerConstant K, k₀,
    normalizedKostlanExpectationLowerConstant_pos hrepair, ?_⟩
  intro s hs
  exact ⟨integrable_sphereSOSError_normalizedKostlan hrepair hs,
    normalizedKostlan_expectation_lower_of_repair hrepair hs⟩

end AverageCase
end OptimalConvergenceRates

end
