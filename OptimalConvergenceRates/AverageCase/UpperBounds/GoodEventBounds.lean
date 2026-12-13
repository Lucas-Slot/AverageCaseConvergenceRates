/-
  From unit-form conditioned certificates to raw and normalized good-event bounds.
-/
import OptimalConvergenceRates.AverageCase.UpperBounds.ConditionedCertificate

open MvPolynomial

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan QuarticConvergence SphereBallTransfers

/-- Fixed degree gives a uniform order after which every Kostlan-coordinate form has a
nonempty sphere-SOS feasible set. -/
theorem eventually_sphereSOSFeasible_form {n D : ℕ} (hn : 3 ≤ n) :
    ∃ s₀ : ℕ, 0 < s₀ ∧ ∀ (G : Form n D) (s : ℕ), s₀ ≤ s →
      (sphereSOSFeasible G.toMvPolynomial s).Nonempty := by
  obtain ⟨C, s₀, _hC, hs₀, hcert⟩ := quarticSphereFixedDegreeCertificate (d := D) hn
  refine ⟨s₀, hs₀, ?_⟩
  intro G s hs
  let eps := C * (spherePolyMax G.toMvPolynomial - spherePolyMin G.toMvPolynomial) /
    (s : ℝ) ^ 4
  have hc := hcert G.toMvPolynomial s G.toMvPolynomial_totalDegree_le hs
  refine ⟨spherePolyMin G.toMvPolynomial - eps, ?_⟩
  change SphereSOSMod
    (G.toMvPolynomial - MvPolynomial.C (spherePolyMin G.toMvPolynomial - eps)) s
  convert hc using 1
  simp only [eps, map_sub]
  ring

/-- Raw and normalized deterministic estimates on the complement of the normalized bad event. -/
def HasConditionedGapBounds (n D : ℕ) : Prop :=
  ∃ C t₀ : ℝ, ∃ s₀ : ℕ,
    0 < C ∧ 0 < t₀ ∧ 0 < s₀ ∧
    ∀ (G : Form n D) (t : ℝ) (s : ℕ),
      G ∉ normalizedSmallHessianEvent n D t →
      0 < t → t < t₀ → s₀ ≤ s →
      sphereSOSError G.bwNormalize.toMvPolynomial s ≤
          C / (t ^ 36 * (s : ℝ) ^ 24) ∧
        sphereSOSError G.toMvPolynomial s ≤
          C * G.bwNorm / (t ^ 36 * (s : ℝ) ^ 24)

/-- A conditioned certificate for BW-unit forms yields both estimates in
`HasConditionedGapBounds`; positive homogeneity supplies the raw estimate. -/
theorem hasConditionedGapBounds_of_certificate {n D : ℕ} (hn : 3 ≤ n)
    (hconditioned : HasConditionedCertificateExponentFive n D) :
    HasConditionedGapBounds n D := by
  obtain ⟨C, t₀, sc, hC, ht₀, hsc, hbound⟩ := hconditioned
  obtain ⟨sf, hsf, hfeasible⟩ := eventually_sphereSOSFeasible_form (D := D) hn
  refine ⟨C, t₀, max sc sf, hC, ht₀, lt_of_lt_of_le hsc (le_max_left _ _), ?_⟩
  intro G t s hgood ht htupper hs
  have hscs : sc ≤ s := (le_max_left sc sf).trans hs
  have hsfs : sf ≤ s := (le_max_right sc sf).trans hs
  have hRne : G.bwNorm ≠ 0 := by
    intro hzero
    exact hgood (Or.inl hzero)
  have hRpos : 0 < G.bwNorm := lt_of_le_of_ne (Form.bwNorm_nonneg G) (Ne.symm hRne)
  have hnotSmall : ¬ SmallCriticalHessian G.bwNormalize t := by
    intro hsmall
    exact hgood (Or.inr hsmall)
  have hnormalized := hbound G.bwNormalize t s
    (Form.bwNorm_bwNormalize_of_pos G hRpos) hnotSmall ht htupper hscs
  refine ⟨hnormalized, ?_⟩
  have hpoly : G.toMvPolynomial = MvPolynomial.C G.bwNorm * G.bwNormalize.toMvPolynomial := by
    rw [← Form.toMvPolynomial_smul, Form.bwNorm_smul_bwNormalize G hRpos]
  have hnormalizedFeasible := hfeasible G.bwNormalize s hsfs
  have hrawFeasible := hfeasible G s hsfs
  have hscaledFeasible :
      (sphereSOSFeasible (MvPolynomial.C G.bwNorm * G.bwNormalize.toMvPolynomial) s).Nonempty := by
    rw [← hpoly]
    exact hrawFeasible
  have hhom : sphereSOSError G.toMvPolynomial s =
      G.bwNorm * sphereSOSError G.bwNormalize.toMvPolynomial s := by
    rw [hpoly]
    exact sphereSOSError_const_mul_of_feasible (by omega)
      G.bwNormalize.toMvPolynomial hRpos hnormalizedFeasible hscaledFeasible
  rw [hhom]
  calc
    G.bwNorm * sphereSOSError G.bwNormalize.toMvPolynomial s ≤
        G.bwNorm * (C / (t ^ 36 * (s : ℝ) ^ 24)) :=
      mul_le_mul_of_nonneg_left hnormalized (Form.bwNorm_nonneg G)
    _ = C * G.bwNorm / (t ^ 36 * (s : ℝ) ^ 24) := by ring

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
