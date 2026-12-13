import OptimalConvergenceRates.AverageCase.UpperBounds.EventualAveragingExponentFive

/-!
# Exponent-five bounds from the analytic inputs

This file exposes the `s = 5` upper-bound conclusion directly from the two research-level
analytic inputs of the argument: the zeroth- and fourth-weighted raw
small-Hessian tail estimates and the conditioned finite-order certificate.  Eventual integrability
and monotonicity are proved from
the repository's fixed-degree sphere certificate.
-/

open MeasureTheory
open scoped ProbabilityTheory

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan QuarticConvergence SphereBallTransfers

/-- The remaining analytic inputs for the expected exponent-five upper bound.  The dimension
and degree parameters record the theorem's intended range: `n ≥ 3`, even `D ≥ 2`. -/
structure ExponentFiveAnalyticInputs (n D : ℕ)
    (_hn : 3 ≤ n) (_hD : 2 ≤ D) (_hEven : Even D) where
  rawSmallHessianTails : HasRequiredLIntegralSmallHessianTails n D
  conditionedCertificate : HasConditionedCertificateExponentFive n D

/-- Expected raw and normalized hierarchy gaps are nonincreasing after a common threshold at
which both fixed-degree feasibility and integrability hold. -/
theorem eventually_antitone_kostlan_meanGaps {n D : ℕ} (hn : 3 ≤ n) :
    ∃ s₀ : ℕ, 0 < s₀ ∧
      (∀ {r s : ℕ}, s₀ ≤ r → r ≤ s →
        kostlanMeanGap n D s ≤ kostlanMeanGap n D r) ∧
      (∀ {r s : ℕ}, s₀ ≤ r → r ≤ s →
        normalizedKostlanMeanGap n D s ≤ normalizedKostlanMeanGap n D r) := by
  obtain ⟨sf, hsf, hfeasible⟩ := eventually_sphereSOSFeasible_form (D := D) hn
  obtain ⟨si, hsi, hintegrable⟩ := hasIntegrableGaps (D := D) hn
  refine ⟨max sf si, hsf.trans_le (le_max_left _ _), ?_, ?_⟩
  · intro r s hr hrs
    have hfr : sf ≤ r := (le_max_left sf si).trans hr
    have hir : si ≤ r := (le_max_right sf si).trans hr
    have his : si ≤ s := hir.trans hrs
    unfold kostlanMeanGap
    exact integral_mono (hintegrable s his).1 (hintegrable r hir).1 fun G ↦
      sphereSOSError_antitone_of_feasible G.toMvPolynomial
        (sphereSet_nonempty (by omega)) (hfeasible G r hfr) hrs
  · intro r s hr hrs
    have hfr : sf ≤ r := (le_max_left sf si).trans hr
    have hir : si ≤ r := (le_max_right sf si).trans hr
    have his : si ≤ s := hir.trans hrs
    unfold normalizedKostlanMeanGap
    exact integral_mono (hintegrable s his).2 (hintegrable r hir).2 fun G ↦
      sphereSOSError_antitone_of_feasible G.bwNormalize.toMvPolynomial
        (sphereSet_nonempty (by omega)) (hfeasible G.bwNormalize r hfr) hrs

/-- The expected unnormalized Kostlan sphere-SOS gap is `O((s+1)⁻⁵)`, derived from the
explicit analytic inputs rather than an assumed square-order estimate. -/
theorem kostlan_meanGap_upper_five_of_analytic_inputs {n D : ℕ}
    {hn : 3 ≤ n} {hD : 2 ≤ D} {hEven : Even D}
    (h : ExponentFiveAnalyticInputs n D hn hD hEven) :
    ∃ (C : ℝ) (s₀ : ℕ), 0 < C ∧ ∀ s : ℕ, s₀ ≤ s →
      Integrable (fun G : Form n D ↦ sphereSOSError G.toMvPolynomial s) (law n D) ∧
      (law n D)[fun G : Form n D ↦ sphereSOSError G.toMvPolynomial s] ≤
        C / ((s : ℝ) + 1) ^ 5 := by
  obtain ⟨C, k₀, hC, hsquare⟩ := exists_kostlan_square_bounds hn
    (hasNormalizedSmallHessianTail_of_weighted
      (hasRequiredRawSmallHessianTails_of_lintegral h.rawSmallHessianTails))
    h.conditionedCertificate
  obtain ⟨monotoneFrom, _hmonotoneFrom, hrawAnti, _hnormalizedAnti⟩ :=
    eventually_antitone_kostlan_meanGaps (D := D) hn
  obtain ⟨C', sb, hC', hbound⟩ := eventually_antitone_fifth_power_bound_of_square_bound
    (kostlanMeanGap n D) C k₀ monotoneFrom hC hrawAnti (fun k hk ↦ (hsquare k hk).1)
  obtain ⟨si, _hsi, hintegrable⟩ := hasIntegrableGaps (D := D) hn
  refine ⟨C', max sb si, hC', ?_⟩
  intro s hs
  have hsb : sb ≤ s := (le_max_left sb si).trans hs
  have hsi : si ≤ s := (le_max_right sb si).trans hs
  exact ⟨(hintegrable s hsi).1, hbound s hsb⟩

/-- The expected Bombieri--Weyl-normalized Kostlan sphere-SOS gap is `O((s+1)⁻⁵)`,
derived from the explicit analytic inputs. -/
theorem normalizedKostlan_meanGap_upper_five_of_analytic_inputs {n D : ℕ}
    {hn : 3 ≤ n} {hD : 2 ≤ D} {hEven : Even D}
    (h : ExponentFiveAnalyticInputs n D hn hD hEven) :
    ∃ (C : ℝ) (s₀ : ℕ), 0 < C ∧ ∀ s : ℕ, s₀ ≤ s →
      Integrable
        (fun G : Form n D ↦ sphereSOSError G.bwNormalize.toMvPolynomial s) (law n D) ∧
      (law n D)[fun G : Form n D ↦ sphereSOSError G.bwNormalize.toMvPolynomial s] ≤
        C / ((s : ℝ) + 1) ^ 5 := by
  obtain ⟨C, k₀, hC, hsquare⟩ := exists_kostlan_square_bounds hn
    (hasNormalizedSmallHessianTail_of_weighted
      (hasRequiredRawSmallHessianTails_of_lintegral h.rawSmallHessianTails))
    h.conditionedCertificate
  obtain ⟨monotoneFrom, _hmonotoneFrom, _hrawAnti, hnormalizedAnti⟩ :=
    eventually_antitone_kostlan_meanGaps (D := D) hn
  obtain ⟨C', sb, hC', hbound⟩ := eventually_antitone_fifth_power_bound_of_square_bound
    (normalizedKostlanMeanGap n D) C k₀ monotoneFrom hC hnormalizedAnti
      (fun k hk ↦ (hsquare k hk).2)
  obtain ⟨si, _hsi, hintegrable⟩ := hasIntegrableGaps (D := D) hn
  refine ⟨C', max sb si, hC', ?_⟩
  intro s hs
  have hsb : sb ≤ s := (le_max_left sb si).trans hs
  have hsi : si ≤ s := (le_max_right sb si).trans hs
  exact ⟨(hintegrable s hsi).2, hbound s hsb⟩

/-- Combined raw and normalized expected sphere-SOS upper bound with exponent `5`. -/
theorem kostlan_raw_and_normalized_meanGap_upper_five_of_analytic_inputs {n D : ℕ}
    {hn : 3 ≤ n} {hD : 2 ≤ D} {hEven : Even D}
    (h : ExponentFiveAnalyticInputs n D hn hD hEven) :
    ∃ (C : ℝ) (s₀ : ℕ), 0 < C ∧ ∀ s : ℕ, s₀ ≤ s →
      Integrable (fun G : Form n D ↦ sphereSOSError G.toMvPolynomial s) (law n D) ∧
      Integrable
        (fun G : Form n D ↦ sphereSOSError G.bwNormalize.toMvPolynomial s) (law n D) ∧
      (law n D)[fun G : Form n D ↦ sphereSOSError G.toMvPolynomial s] ≤
        C / ((s : ℝ) + 1) ^ 5 ∧
      (law n D)[fun G : Form n D ↦ sphereSOSError G.bwNormalize.toMvPolynomial s] ≤
        C / ((s : ℝ) + 1) ^ 5 := by
  obtain ⟨Cr, sr, hCr, hr⟩ := kostlan_meanGap_upper_five_of_analytic_inputs h
  obtain ⟨Cn, sn, hCn, hnrm⟩ := normalizedKostlan_meanGap_upper_five_of_analytic_inputs h
  refine ⟨max Cr Cn, max sr sn, hCr.trans_le (le_max_left _ _), ?_⟩
  intro s hs
  have hsr : sr ≤ s := (le_max_left sr sn).trans hs
  have hsn : sn ≤ s := (le_max_right sr sn).trans hs
  obtain ⟨hir, hbr⟩ := hr s hsr
  obtain ⟨hin, hbn⟩ := hnrm s hsn
  refine ⟨hir, hin, ?_, ?_⟩
  · exact hbr.trans <| div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
  · exact hbn.trans <| div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
