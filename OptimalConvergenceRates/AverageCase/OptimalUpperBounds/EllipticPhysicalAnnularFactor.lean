import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticShiftedAnnularFactor

/-! The two squared amplitude bounds at a fixed physical radius for the
elliptic conic, in terms of the sampling error and harmonic size. -/

noncomputable section

open Set Metric Complex Finset
open scoped ComplexConjugate ComplexOrder Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_physical_annular_factor {b c M : ℝ} (hb : 0 < b) (hc : 0 < c) (hM : 0 ≤ M) (N : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {r s R τ β : ℝ}, 0 < r → r < s → 1/4 ≤ s → s < 1 → 0 < R →
      2*R ≤ b → b/R < r⁻¹ → 0 < τ → 0 < β → ∀ {f : ℂ → ℂ},
      AnalyticOnNhd ℂ f (openAnnulus r r⁻¹) → (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ f z) →
      (∀ z : ℂ, ‖z‖ = s ∨ ‖z‖ = s⁻¹ → c*τ*R^4*β ≤ ‖f z‖) →
      (∀ z : ℂ, ‖z‖ = 1 → ‖f z‖ ≤ M*τ*R^4*β) →
      (∀ z : ℂ, ‖z‖ = b/R → ‖f z‖ ≤ M*τ) →
      ∀ T : Finset ℂ, (∀ z ∈ T, z ∈ closedAnnulus s s⁻¹) →
      (∀ z ∈ closedAnnulus s s⁻¹, f z = 0 → z ∈ T) →
      (∑ z ∈ T, analyticOrderNatAt f z) ≤ N →
      ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H (openAnnulus r r⁻¹) ∧
        (∀ z ∈ openAnnulus r r⁻¹, H z*ellipticCircleReflect H z = f z) ∧
        (∀ z : ℂ, ‖z‖ = R/b → ‖H z‖^2 ≤ K*τ*β) ∧
        (∀ z : ℂ, ‖z‖ = b/R → ‖H z‖^2 ≤ K*τ/β) := by
  let K := max (b^4*M) (M^2*256^N/(b^4*c))
  have hKi : b^4*M ≤ K := le_max_left ..
  have hKo : M^2*256^N/(b^4*c) ≤ K := le_max_right ..
  refine ⟨K,(by positivity : 0 ≤ b^4*M).trans hKi,?_⟩
  intro r s R τ β hr hrs hs hs₁ hR hRb hrb hτ hβ f hf hn hsmall hcircle houter T hT hroots hN
  obtain ⟨H,hH,he,hbnd⟩ := elliptic_shifted_annular_factor hr hrs hs hs₁
    (by positivity : 0 < c*τ*R^4*β) hf hn hsmall hcircle T hT hroots hN
  obtain ⟨hinner,hout⟩ := hbnd (b/R) ((le_div_iff₀ hR).mpr hRb) hrb
  refine ⟨H,hH,he,?_,?_⟩
  · intro z hz
    have hi := hinner z (by simpa only [inv_div] using hz)
    calc ‖H z‖^2 ≤ (b/R)^4*(M*τ*R^4*β) := hi
         _ = (b^4*M)*τ*β := by field_simp [hR.ne']
         _ ≤ K*τ*β := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKi hτ.le) hβ.le
  · intro z hz
    have hsquare := pow_le_pow_left₀ (norm_nonneg _) (houter z hz) 2
    have hden : 0 ≤ (b/R)^4*(c*τ*R^4*β/256^N) := by positivity
    calc ‖H z‖^2 ≤ ‖f z‖^2/((b/R)^4*(c*τ*R^4*β/256^N)) := hout z hz
         _ ≤ (M*τ)^2/((b/R)^4*(c*τ*R^4*β/256^N)) := div_le_div_of_nonneg_right hsquare hden
         _ = (M^2*256^N/(b^4*c))*τ/β := by field_simp [hR.ne',hb.ne',hc.ne',hτ.ne',hβ.ne']
         _ ≤ K*τ/β := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKo hτ.le) hβ.le

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
