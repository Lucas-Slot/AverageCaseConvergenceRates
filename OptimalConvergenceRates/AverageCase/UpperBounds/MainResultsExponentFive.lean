import OptimalConvergenceRates.AverageCase.UpperBounds.AveragingExponentFive
import OptimalConvergenceRates.AverageCase.UpperBounds.UnconditionalAmbientConstruction

/-!
# Expected sphere-SOS upper bound with exponent five

This file gives the public, distribution-level conclusion of the square-order averaging
argument.  The polynomial is visibly sampled from the generic Kostlan product law, and both
conclusions are genuine Mathlib expectations of the repository's real sphere-SOS error.

The final combined result is unconditional.  The auxiliary `HasExponentFiveSquareBounds`
interface is retained because it is a convenient reusable abstraction of the last averaging
step, but the public theorem below obtains all of its deterministic and probabilistic inputs
from the concrete Kostlan and finite-patch constructions.
-/

open MeasureTheory
open scoped ProbabilityTheory

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan

/-- The square-order estimate that remains after combining the new probabilistic and
deterministic ingredients.  Its hypotheses record the intended range `n ≥ 3`, even `D ≥ 2`.
The integrability fields are stated for all orders because they are also part of the public
theorem, while the quantitative input is needed only at square orders. -/
structure HasExponentFiveSquareBounds (n D : ℕ)
    (_hn : 3 ≤ n) (_hD : 2 ≤ D) (_hEven : Even D) where
  constant : ℝ
  firstRootOrder : ℕ
  constant_pos : 0 < constant
  raw_integrable : ∀ s : ℕ,
    Integrable (fun G : Form n D ↦ sphereSOSError G.toMvPolynomial s) (law n D)
  normalized_integrable : ∀ s : ℕ,
    Integrable (fun G : Form n D ↦ sphereSOSError G.bwNormalize.toMvPolynomial s) (law n D)
  raw_antitone : Antitone (kostlanMeanGap n D)
  normalized_antitone : Antitone (normalizedKostlanMeanGap n D)
  raw_square_bound : ∀ k : ℕ, max firstRootOrder 1 ≤ k →
    kostlanMeanGap n D (k ^ 2) ≤ constant / (k : ℝ) ^ 10
  normalized_square_bound : ∀ k : ℕ, max firstRootOrder 1 ≤ k →
    normalizedKostlanMeanGap n D (k ^ 2) ≤ constant / (k : ℝ) ^ 10

/-- The expected unnormalized Kostlan gap is `O((s+1)⁻⁵)`, conditional only on the explicitly
named square-order analytic estimate. -/
theorem kostlan_meanGap_upper_five {n D : ℕ}
    {hn : 3 ≤ n} {hD : 2 ≤ D} {hEven : Even D}
    (h : HasExponentFiveSquareBounds n D hn hD hEven) :
    ∃ (C : ℝ) (s₀ : ℕ), 0 < C ∧ ∀ s : ℕ, s₀ ≤ s →
      Integrable (fun G : Form n D ↦ sphereSOSError G.toMvPolynomial s) (law n D) ∧
      (law n D)[fun G : Form n D ↦ sphereSOSError G.toMvPolynomial s] ≤
        C / ((s : ℝ) + 1) ^ 5 := by
  obtain ⟨C, s₀, hC, hbound⟩ := antitone_fifth_power_bound_of_square_bound
    (kostlanMeanGap n D) h.constant h.firstRootOrder h.constant_pos
    h.raw_antitone h.raw_square_bound
  refine ⟨C, s₀, hC, ?_⟩
  intro s hs
  exact ⟨h.raw_integrable s, hbound s hs⟩

/-- The expected Bombieri--Weyl-normalized Kostlan gap is `O((s+1)⁻⁵)`, conditional only on
the explicitly named square-order analytic estimate. -/
theorem normalizedKostlan_meanGap_upper_five {n D : ℕ}
    {hn : 3 ≤ n} {hD : 2 ≤ D} {hEven : Even D}
    (h : HasExponentFiveSquareBounds n D hn hD hEven) :
    ∃ (C : ℝ) (s₀ : ℕ), 0 < C ∧ ∀ s : ℕ, s₀ ≤ s →
      Integrable
        (fun G : Form n D ↦ sphereSOSError G.bwNormalize.toMvPolynomial s) (law n D) ∧
      (law n D)[fun G : Form n D ↦ sphereSOSError G.bwNormalize.toMvPolynomial s] ≤
        C / ((s : ℝ) + 1) ^ 5 := by
  obtain ⟨C, s₀, hC, hbound⟩ := antitone_fifth_power_bound_of_square_bound
    (normalizedKostlanMeanGap n D) h.constant h.firstRootOrder h.constant_pos
    h.normalized_antitone h.normalized_square_bound
  refine ⟨C, s₀, hC, ?_⟩
  intro s hs
  exact ⟨h.normalized_integrable s, hbound s hs⟩

/-- Combined unconditional exponent-five result for the raw and normalized Kostlan models. -/
theorem kostlan_raw_and_normalized_meanGap_upper_five {n D : ℕ}
    {hn : 3 ≤ n} {hD : 2 ≤ D} {hEven : Even D} :
    ∃ (C : ℝ) (s₀ : ℕ), 0 < C ∧ ∀ s : ℕ, s₀ ≤ s →
      Integrable (fun G : Form n D ↦ sphereSOSError G.toMvPolynomial s) (law n D) ∧
      Integrable
        (fun G : Form n D ↦ sphereSOSError G.bwNormalize.toMvPolynomial s) (law n D) ∧
      (law n D)[fun G : Form n D ↦ sphereSOSError G.toMvPolynomial s] ≤
        C / ((s : ℝ) + 1) ^ 5 ∧
      (law n D)[fun G : Form n D ↦ sphereSOSError G.bwNormalize.toMvPolynomial s] ≤
        C / ((s : ℝ) + 1) ^ 5 :=
  kostlan_raw_and_normalized_meanGap_upper_five_of_naturalScaleAmbientDerivativeConstruction
    (hn := hn) (hD := hD) (hEven := hEven)
    (hasProjectedFactorNaturalScaleAmbientDerivativeConstruction hn)

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
