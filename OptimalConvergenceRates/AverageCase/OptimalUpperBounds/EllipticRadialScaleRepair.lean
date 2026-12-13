import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticTargetDiskRepair
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TiltModulus

/-! Localized repair on the radial scales of the elliptic two-line test.
The disk radius, growth threshold, relative height and factor bound can all use
the same enlarged constant as the nonlinear window in the Gaussian integral. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_radial_scale_repair {c D E T : ℝ} (hc : 0 < c) (hD : 1 ≤ D) (hE : 1 ≤ E) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ K ≥ B, ∃ ε : ℝ, 0 < ε ∧
    ∀ (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ},
      HasFPowerSeriesAt P.f p 0 → 128*max 1 T ≤ (P.L : ℝ) → ∀ {τ U : ℝ},
      0 < τ → 0 < U → τ ≤ ε → τ ≤ E*U^2 → U^5 ≤ E*τ → (P.f 0).re ≤ D →
      (∀ j ∈ Set.Icc 1 4, ∀ v : Fin 2 → ℝ, ‖v‖ ≤ 1 → |directionalCoeff p (realSlice v) j| ≤ D*U^(4-j)) →
      (∀ v : Fin 2 → ℝ, c*ellipticRadius v^4 ≤ directionalCoeff p (realSlice v) 4) →
      (∀ v : Fin 2 → ℝ, ‖v‖ ≤ 1 → |directionalCoeff p (realSlice v) 5| ≤ D*τ) →
      P.K/(P.L : ℝ)^2 ≤ D*τ →
      (∃ h ∈ Set.Icc 0 (K*τ*U^5), ∃ m ≤ 37, LocalSquareFactors P.f T h K m) ∧
      (HasQuadraticGrowth (fun v ↦ (P.f (realSlice (WithLp.ofLp v))).re) (tiltSamplingDisk (K*U)) (K*τ*U^3) 0 →
        ∃ m ≤ 37, LocalSquareFactors P.f T 0 K m) := by
  obtain ⟨B,ε₀,hB,hε₀,repair⟩ := elliptic_target_disk_repair (T := T) hc hD
  refine ⟨B,hB,?_⟩
  intro K hBK
  have hK : 0 < K := zero_lt_one.trans_le (hB.trans hBK)
  have hE₀ := zero_lt_one.trans_le hE
  let s := (K*E)⁻¹
  have hs : 0 < s := inv_pos.mpr (mul_pos hK hE₀)
  refine ⟨min ε₀ (s^5/E),lt_min hε₀ (by positivity),?_⟩
  intro P p hp hL τ U hτ hU hτε hτU hUτ h₀ hrows hpos h₅ h₆
  have hτ' := (le_div_iff₀ hE₀).mp (hτε.trans (min_le_right ..))
  have hUs : U ≤ s := le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) hs.le (hUτ.trans (by linarith only [hτ']))
  have hscale : K*E*U ≤ 1 := (mul_le_mul_of_nonneg_left hUs (mul_nonneg hK.le hE₀.le)).trans_eq
    (mul_inv_cancel₀ (mul_pos hK hE₀).ne')
  have hKU : K*U ≤ 1 := (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hK.le hE) hU.le).trans hscale
  have hBτ : B*τ ≤ U := calc
    _ ≤ K*(E*U^2) := mul_le_mul hBK hτU hτ.le hK.le
    _ = (K*E*U)*U := by ring
    _ ≤ U := mul_le_of_le_one_left hU.le hscale
  obtain ⟨shifted,success⟩ := repair P hp hL hτ hU hBτ (hτε.trans (min_le_left ..))
    (mul_le_mul_of_nonneg_right hBK hU.le) (hKU.trans (by linarith only [le_max_left 1 T])) h₀ hrows hpos h₅ h₆
  constructor
  · obtain ⟨h,hh,m,hm,hf⟩ := shifted
    exact ⟨h,⟨hh.1,hh.2.trans (by gcongr)⟩,m,hm,hf.mono le_rfl hBK⟩
  · intro hg
    obtain ⟨m,hm,hf⟩ := success (hg.mono (by gcongr))
    exact ⟨m,hm,hf.mono le_rfl hBK⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
