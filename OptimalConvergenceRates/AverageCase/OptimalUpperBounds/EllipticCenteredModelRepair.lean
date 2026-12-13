import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticCenteredModelBounds
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticRadialScaleRepair

/-! Localized repair in the harmonic coordinates of the two-line elliptic
shell test. The Gaussian growth predicate acts on the actual fine objective. -/

noncomputable section

open Set Metric Complex Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_centered_model_repair {D E b : ℝ} (hD : 1 ≤ D) (hE : 1 ≤ E) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ K ≥ B, ∃ ε : ℝ, 0 < ε ∧
    ∀ (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ},
      HasFPowerSeriesAt P.f p 0 → 128*max 1 b ≤ (P.L : ℝ) → ∀ {τ U : ℝ},
      0 < τ → 0 < U → τ ≤ ε → τ ≤ E*U^2 → U^5 ≤ E*τ → (P.f 0).re ≤ D →
      (∀ v : Fin 2 → ℝ, ‖v‖ ≤ 1 → |directionalCoeff p (realSlice v) 5| ≤ D*τ) →
      P.K/(P.L : ℝ)^2 ≤ D*τ →
      ∀ (d a : ℝ) (l H c T k : ℂ), |a| ≤ D*U^2 → ‖l‖ ≤ D*U^3 → ‖H‖ ≤ D*U^2 →
      ‖c‖ ≤ D*U → ‖T‖ ≤ D*U → ‖k‖ ≤ 1/2 →
      (∀ z : ℂ, (∑ j ∈ range 5, p j (fun _ ↦ realSlice (ellipticPlanePoint z))).re =
        d+ellipticCenteredPolynomial a l H c T k z) →
      (∃ h ∈ Set.Icc 0 (K*τ*U^5), ∃ m ≤ 37, LocalSquareFactors P.f b h K m) ∧
      (HasQuadraticGrowth (fun v ↦ (P.f (realSlice (WithLp.ofLp v))).re) (tiltSamplingDisk (K*U)) (K*τ*U^3) 0 →
        ∃ m ≤ 37, LocalSquareFactors P.f b 0 K m) := by
  have hDD : D ≤ 64*D := by linarith
  obtain ⟨B,hB,repair⟩ := elliptic_radial_scale_repair (T := b) (by norm_num : (0 : ℝ) < 1/2) (hD.trans hDD) hE
  refine ⟨B,hB,?_⟩
  intro K hBK
  obtain ⟨ε,hε,H⟩ := repair K hBK
  refine ⟨ε,hε,?_⟩
  intro P p hp hL τ U hτ hU hτε hτU hUτ h₀ h₅ h₆ d a l H₂ c T k ha hl hH hc hT hk hjet
  obtain ⟨hrow,hpos⟩ := elliptic_centered_model_row_bounds p d a l H₂ c T k hD hU.le ha hl hH hc hT hk hjet
  have hf := mul_le_mul_of_nonneg_right hDD hτ.le
  exact H P hp hL hτ hU hτε hτU hUτ (h₀.trans hDD) hrow hpos (fun v hv ↦ (h₅ v hv).trans hf) (h₆.trans hf)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
