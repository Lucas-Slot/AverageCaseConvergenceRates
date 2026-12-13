import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticBoundedRadialCertificate
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticCoarseParentProfile
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexRemainderTests

/-! A failed centered Taylor parent with a positive radial parameter satisfies
the conic cutoff R⁵ ≤ Cτ, on the original fixed target. -/

noncomputable section

open Set Metric Complex Finset
open scoped ComplexConjugate ComplexOrder Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_parent_positive_radial_cutoff {b D T₀ : ℝ} (hb : 16 ≤ b) (hD : 1 ≤ D) (hT₀ : 1 ≤ T₀) :
    ∃ C K : ℝ, 0 < C ∧ 0 ≤ K ∧ ∀ (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ},
      HasFPowerSeriesAt P.f p 0 → T₀*(8*b) ≤ (P.L:ℝ)/2 → ∀ {R τ : ℝ}, 0 < R → R ≤ T₀ → 0 < τ → τ ≤ 1 →
      (∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1 → |directionalCoeff p (realSlice x) 5| ≤ D*τ) →
      2*P.K/(P.L:ℝ)^2 ≤ D*τ → ∀ (d : ℝ) (l H c T k : ℂ), ‖l‖ ≤ D*τ → ‖H‖ ≤ D*τ →
      ‖c‖ ≤ D*τ → ‖T‖ ≤ D*τ^2 → ‖k‖ ≤ D*τ →
      (∀ z : ℂ, (∑ j ∈ range 5, p j (fun _ ↦ realSlice (ellipticPlanePoint z))).re =
        d+ellipticCenteredPolynomial (R^2) l H c T k z) →
      ¬ LocalSquareFactors P.f (b/64) 0 (K+max 0 d) 4 → R^5 ≤ C*τ := by
  let L := T₀*(2*b)
  have hL : 16 ≤ L := (by linarith only [hb] : 16 ≤ 2*b).trans
    (le_mul_of_one_le_left (by linarith only [hb]) hT₀)
  have h4 : 4*L = T₀*(8*b) := by dsimp only [L]; ring
  obtain ⟨V,hV,bounds⟩ := elliptic_coarse_parent_profile hL hD
  obtain ⟨κ,K,hκ,hK,cert⟩ := elliptic_bounded_radial_certificate hb hV hT₀
  refine ⟨κ⁻¹,K,inv_pos.mpr hκ,hK,?_⟩
  intro P p hp hPL R τ hR hRT hτ hτ₁ h₅ h₆ d l H c T k hl hH hc hT hk hjet hfail
  by_contra! hbad
  have htR : τ ≤ κ*R^5 := by
    have hh := mul_le_mul_of_nonneg_left hbad.le hκ.le
    simpa only [←mul_assoc,mul_inv_cancel₀ hκ.ne',one_mul] using hh
  obtain ⟨hX,bnd,pos⟩ := bounds P hp (h4.trans_le hPL) hτ.le hτ₁ h₅ h₆ d (R^2) l H c T k hl hH hc hT hk hjet
  rw [h4] at hX bnd pos
  have Hsq := cert hR hRT hτ htR hX bnd pos
  apply hfail (Hsq.congr_real (fun x _ ↦ ?_))
  have he := elliptic_parent_profile_real P hp d (R^2) l H c T k hjet _ (ellipticNullCoordinates_real x)
  simpa only [Function.comp_apply,ellipticCartesianCoordinates_null] using he

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
