import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticParentConicBounds

/-! Reconstruction and uniform control of the perturbation on any fixed bidisk,
before the choice of a radial bin. -/

noncomputable section

open Set Metric Complex Finset
open scoped ComplexConjugate ComplexOrder Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_coarse_parent_profile {b D : ℝ} (hb : 16 ≤ b) (hD : 1 ≤ D) :
    ∃ V : ℝ, 1 ≤ V ∧ ∀ (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ},
      HasFPowerSeriesAt P.f p 0 → 4*b ≤ (P.L:ℝ)/2 → ∀ {τ : ℝ}, 0 ≤ τ → τ ≤ 1 →
      (∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1 → |directionalCoeff p (realSlice x) 5| ≤ D*τ) →
      2*P.K/(P.L:ℝ)^2 ≤ D*τ → ∀ (d a : ℝ) (l H c T k : ℂ), ‖l‖ ≤ D*τ → ‖H‖ ≤ D*τ →
      ‖c‖ ≤ D*τ → ‖T‖ ≤ D*τ^2 → ‖k‖ ≤ D*τ →
      (∀ z : ℂ, (∑ j ∈ range 5, p j (fun _ ↦ realSlice (ellipticPlanePoint z))).re =
        d+ellipticCenteredPolynomial a l H c T k z) →
      let X := ellipticParentPerturbation P p (ellipticTaylorHarmonics l H c k) T
      AnalyticOnNhd ℂ X (ball 0 (4*b)) ∧ (∀ w ∈ ball (0 : ℂ × ℂ) (4*b), ‖X w‖ ≤ V*τ) ∧
        ∀ w ∈ ball (0 : ℂ × ℂ) (4*b), w.2=conj w.1 → 0 ≤ ellipticPhysicalProfile a d X w := by
  have hD₀ := zero_le_one.trans hD
  obtain ⟨V,hV,bounds⟩ := elliptic_parent_conic_bounds hb hD zero_le_one hD₀
  refine ⟨V,hV,?_⟩
  intro P p hp hL τ hτ hτ₁ h₅ h₆ d a l H c T k hl hH hc hT hk hjet X
  let h := ellipticTaylorHarmonics l H c k
  have hnorm : ‖h‖ ≤ D*τ := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hD₀ hτ)).mpr
    intro i
    fin_cases i <;> norm_num [h,ellipticTaylorHarmonics,norm_div] <;>
      linarith only [hl,hH,hc,hk,mul_nonneg hD₀ hτ]
  have hmode : ellipticScaledModes 1 h=h := by ext j; simp [ellipticScaledModes]
  obtain ⟨ha,hbX,_⟩ := bounds P hp hL (R:=1) zero_lt_one le_rfl hτ hτ₁ (by simpa using hτ₁)
    hD₀ le_rfl h₅ h₆ h T hT (by rw [hmode,one_pow,mul_one,mul_comm τ]; exact hnorm)
  refine ⟨ha,hbX,?_⟩
  intro w hw hr
  rw [elliptic_parent_profile_real P hp d a l H c T k hjet w hr,ellipticCartesianCoordinates_real hr]
  apply P.family.nonnegative
  rw [←norm_realSlice_eq,←ellipticCartesianCoordinates_real hr]
  linarith only [ellipticCartesianCoordinates_norm w,mem_ball_zero_iff.mp hw,hL,P.L.coe_nonneg]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
