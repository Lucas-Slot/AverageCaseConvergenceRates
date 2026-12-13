import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticInitialRadialBound
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticFailedCenteredChart

/-! The sharp harmonic windows, repair height and failure of quadratic growth
on a centered near-round chart follow from the coarse angular rows alone. -/

noncomputable section

open Set Metric Complex Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_failed_centered_chart_of_coarse_jets {D b : ℝ} (hD : 1 ≤ D) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ K ≥ B, ∃ ε : ℝ, 0 < ε ∧
      ∀ (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ},
      HasFPowerSeriesAt P.f p 0 → ∀ {τ : ℝ}, 0 < τ → τ ≤ ε →
      1/(P.L:ℝ)^2 ≤ D*τ^2 → 2*P.K/(P.L:ℝ)^2 ≤ D*τ^2 →
      (∀ i : Fin 5, ∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1 → |directionalCoeff p (realSlice x) i| ≤ D) →
      (∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1 → |directionalCoeff p (realSlice x) 5| ≤ D*τ) →
      ∀ (d a : ℝ) (l H c T k : ℂ), ‖l‖ ≤ D*τ →
      ‖H‖ ≤ D*τ → ‖c‖ ≤ D*τ → ‖T‖ ≤ D*τ^2 → ‖k‖ ≤ D*τ →
      (∀ z : ℂ, (∑ j ∈ range 5, p j (fun _ ↦ realSlice (ellipticPlanePoint z))).re =
        d+ellipticCenteredPolynomial a l H c T k z) →
      (¬∃ s ≤ 37, LocalSquareFactors P.f b 0 K s) →
      ∃ (bin : EllipticRadialBin) (ρ : ℝ), 0 < ρ ∧ ρ ≤ 1/2 ∧ τ ≤ B*ρ^2 ∧ ρ^5 ≤ B*τ ∧
        (match bin with | .small => ρ = Real.sqrt τ | .positive => 0 < a ∧ ρ = Real.sqrt a) ∧
        ∀ U : ℝ, ρ ≤ U → U ≤ 2*ρ → K*τ*U^3 ≤ 1 ∧ bin.admissible K τ U ∧
          bin.centeredBounds K τ U a l H c k ∧
          (∃ h ∈ Set.Icc 0 (K*τ*U^5), ∃ m ≤ 37, LocalSquareFactors P.f b h K m) ∧
          ¬ HasQuadraticGrowth (fun v ↦ (P.f (realSlice (WithLp.ofLp v))).re)
            (tiltSamplingDisk (K*U)) (K*τ*U^3) 0 := by
  obtain ⟨C,J,δ,hC,_,hδ,radial⟩ := elliptic_initial_radial_bound (b:=b) hD
  let D' := max D C
  have hDD : D ≤ D' := le_max_left ..
  obtain ⟨B,hB,chart⟩ := elliptic_failed_centered_chart (b:=b) (hD.trans hDD)
  refine ⟨max B J,hB.trans (le_max_left ..),?_⟩
  intro K hBK
  obtain ⟨ε,hε,H⟩ := chart K ((le_max_left ..).trans hBK)
  refine ⟨min δ ε,lt_min hδ hε,?_⟩
  intro P p hp τ hτ hτε hr hk hlow h₅ d a l Q c T k hl hQ hc hT hk' hjet hfail
  have ha := (radial P hp hτ (hτε.trans (min_le_left ..)) hr hk hlow h₅ d a l Q c T k hl hQ hc hT hk' hjet
    (fun ⟨s,hs,S⟩ ↦ hfail ⟨s,hs.trans (by decide),S.mono le_rfl ((le_max_right ..).trans hBK)⟩)).1
  have h₁ := mul_le_mul_of_nonneg_right hDD hτ.le
  have h₂ := mul_le_mul_of_nonneg_right hDD (sq_nonneg τ)
  obtain ⟨bin,ρ,hρ,hρ₁,hτρ,hρτ,hbin,hwin⟩ := H P hp hτ (hτε.trans (min_le_right ..))
    (hr.trans h₂) (hk.trans h₂) (fun i x hx ↦ (hlow i x hx).trans hDD) (fun x hx ↦ (h₅ x hx).trans h₁)
    d a l Q c T k (ha.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _)))
    (hl.trans h₁) (hQ.trans h₁) (hc.trans h₁) (hT.trans h₂) (hk'.trans h₁) hjet hfail
  exact ⟨bin,ρ,hρ,hρ₁,hτρ.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg ρ)),
    hρτ.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hτ.le),hbin,hwin⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
