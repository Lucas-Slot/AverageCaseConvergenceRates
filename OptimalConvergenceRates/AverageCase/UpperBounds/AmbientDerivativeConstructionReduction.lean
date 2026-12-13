import OptimalConvergenceRates.AverageCase.UpperBounds.NaturalScaleAmbientJet
import OptimalConvergenceRates.AverageCase.UpperBounds.AmbientJetConstructionReduction

/-!
# Ordinary ambient derivative interface for the exponent-five construction

This module packages the remaining exact factor construction using pointwise, order-by-order
ordinary Frechet derivative estimates and connects it to the complete kernel and expectation
assembly.
-/

open Finset MvPolynomial Set MeasureTheory
open scoped BigOperators ProbabilityTheory

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan QuarticConvergence SphereBallTransfers

def HasProjectedFactorNaturalScaleAmbientDerivativeConstruction (n D : ℕ) : Prop :=
  ∃ A t₀ : ℝ,
    0 < A ∧ 0 < t₀ ∧ t₀ ≤ 1 ∧
    ∀ (G : Form n D) (t : ℝ),
      G.bwNorm = 1 → ¬ SmallCriticalHessian G t →
      0 < t → t < t₀ →
      ∃ (N : ℕ) (g : Fin N → C(sphereSet n, ℝ))
        (gAmbientVector : (Fin n → ℝ) → EuclideanSpace ℝ (Fin N)),
        (∀ x : sphereSet n,
          MvPolynomial.eval x.1
              (G.toMvPolynomial - MvPolynomial.C (spherePolyMin G.toMvPolynomial)) =
            ∑ j, (g j x) ^ 2) ∧
        (∀ j (x : sphereSet n), g j x = gAmbientVector x.1 j) ∧
        HasNaturalScaleAmbientDerivativeBound 24 t A gAmbientVector

theorem HasProjectedFactorNaturalScaleAmbientDerivativeConstruction.toAmbientJetConstruction
    {n D : ℕ} (h : HasProjectedFactorNaturalScaleAmbientDerivativeConstruction n D) :
    HasProjectedFactorNaturalScaleAmbientJetConstruction n D := by
  obtain ⟨A, t₀, hA, ht₀, ht₀one, hinput⟩ := h
  let C := ambientJetScaleConstant n 24
  refine ⟨C * A, t₀, mul_pos (ambientJetScaleConstant_pos n 24) hA,
    ht₀, ht₀one, ?_⟩
  intro G t hunit hgood ht htupper
  obtain ⟨N, g, gAmbientVector, hfactor, hagree, hderiv⟩ :=
    hinput G t hunit hgood ht htupper
  exact ⟨N, g, gAmbientVector, hfactor, hagree, hderiv.1,
    fun r hr x ↦ hderiv.jetEstimate r hr x⟩

theorem hasProjectedFactorKernelEstimateExponentFive_of_naturalScaleAmbientDerivativeConstruction
    {n D : ℕ} (hn : 3 ≤ n)
    (h : HasProjectedFactorNaturalScaleAmbientDerivativeConstruction n D) :
    HasProjectedFactorKernelEstimateExponentFive n D :=
  hasProjectedFactorKernelEstimateExponentFive_of_naturalScaleAmbientJetConstruction hn
    h.toAmbientJetConstruction

theorem kostlan_raw_and_normalized_meanGap_upper_five_of_naturalScaleAmbientDerivativeConstruction
    {n D : ℕ} {hn : 3 ≤ n} {hD : 2 ≤ D} {hEven : Even D}
    (h : HasProjectedFactorNaturalScaleAmbientDerivativeConstruction n D) :
    ∃ (C : ℝ) (s₀ : ℕ), 0 < C ∧ ∀ s : ℕ, s₀ ≤ s →
      Integrable (fun G : Form n D ↦ sphereSOSError G.toMvPolynomial s) (law n D) ∧
      Integrable
        (fun G : Form n D ↦ sphereSOSError G.bwNormalize.toMvPolynomial s) (law n D) ∧
      (law n D)[fun G : Form n D ↦ sphereSOSError G.toMvPolynomial s] ≤
        C / ((s : ℝ) + 1) ^ 5 ∧
      (law n D)[fun G : Form n D ↦ sphereSOSError G.bwNormalize.toMvPolynomial s] ≤
        C / ((s : ℝ) + 1) ^ 5 :=
  kostlan_raw_and_normalized_meanGap_upper_five_of_naturalScaleAmbientJetConstruction
    (hn := hn) (hD := hD) (hEven := hEven) h.toAmbientJetConstruction

end UpperBounds
end AverageCase
end OptimalConvergenceRates
