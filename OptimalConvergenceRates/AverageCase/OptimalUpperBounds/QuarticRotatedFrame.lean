import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.QuarticRotatedCertificate
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalTangentBounds

/-! The exact projective inverse for a rotated sampled frame has a uniform disk.
The conjugacy uses the same fixed form and the same hard block. -/

noncomputable section

open Set Metric Complex
open OptimalConvergenceRates.AverageCase.Kostlan

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem quartic_rotated_physical_frame {h : ℕ} (T : ChartFrame 2) (U : ChartFrame (3 + h))
    {a δ : ℝ} (ha : a ≠ 0) (hδ : δ ≠ 0)
    (N : (HardFlagAxis h → ℝ) ≃ₗ[ℝ] (HardFlagAxis h → ℝ)) :
    let E := coordinateFlagFrame (sampledBlockFrame a δ ha hδ N)
    let E' := coordinateFlagFrame (sampledBlockFrame a (δ / 2) ha (div_ne_zero hδ two_ne_zero) N)
    let U' := (softFlagRotation h T).trans U
    complexFrame (E'.trans U') = (complexFrame (E.trans U)).comp (contractedFlagMap h T) := by
  intro E E' U'
  let A := complexFrame (E'.trans U')
  let B := (complexFrame (E.trans U)).comp (contractedFlagMap h T)
  have he : A.comp (packFlagProduct h).toContinuousLinearMap = B.comp (packFlagProduct h).toContinuousLinearMap := by
    apply complex_linear_on_flag_real
    intro v w
    change complexFrame (E'.trans U') (packFlagProduct h (realSlice v, realSlice w)) =
      complexFrame (E.trans U) (contractedFlagMap h T (packFlagProduct h (realSlice v, realSlice w)))
    rw [contractedFlagMap_pack]
    have hv := quarticSoftMap_real T v
    change (1 / 2 : ℂ) • complexFrame T (realSlice v) = _ at hv
    have hw : (1 / 2 : ℂ) • realSlice w = realSlice ((1 / 2 : ℝ) • w) := by
      rw [← realSlice_scale]
      norm_num
    rw [hv, hw, packFlagProduct_real, packFlagProduct_real, complexFrame_real, complexFrame_real]
    apply congrArg realSlice
    change U (softFlagRotation h T (physicalBlockPoint ha (div_ne_zero hδ two_ne_zero) N v w)) =
      U (physicalBlockPoint ha hδ N ((1 / 2 : ℝ) • T v) ((1 / 2 : ℝ) • w))
    rw [rotated_physicalBlockPoint]
  apply ContinuousLinearMap.ext
  intro z
  obtain ⟨v, rfl⟩ := (packFlagProduct h).surjective z
  exact DFunLike.congr_fun he v

theorem sampled_rotated_quartic_inverse (h : ℕ) {c δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) (Z : ℝ) :
    ∃ R' C : ℝ, 0 < R' ∧ 0 ≤ C ∧ ∀ {d : ℕ}, 2 ≤ d →
    ∀ {a B t H J M Q V : ℝ} {ha : 0 < a} {p : Fin (3 + h) → ℝ} {U : ChartFrame (3 + h)}
      {F : Form ((3 + h) + 1) (2 * d)} {P : StoppingInput (3 + h)}
      (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V), a ≤ 1 →
      ‖frameParameters p U‖ ≤ Z → ∀ i : Fin 5,
      let T := quarticTestRotation i
      let U' := (softFlagRotation h T).trans U
      let E' := coordinateFlagFrame (sampledBlockFrame a (δ / 2) ha.ne' (div_ne_zero hδ.ne' two_ne_zero) S.N)
      let I' := rotatedQuarticInverse T S.I
      ExactFlagInverse d p (E'.trans U') R' I' ∧ AnalyticOnNhd ℂ I' (ball 0 R') ∧
        ∀ z ∈ ball 0 R', ‖I' z - z‖ ≤ C * ‖z‖^5 := by
  obtain ⟨L, hL, HU⟩ := quartic_rotated_frames_bound h Z
  let D := max 1 (Real.sqrt ((3 / 4 : ℝ) * c))⁻¹
  have hD : 1 ≤ D := le_max_left ..
  have hD₀ := zero_lt_one.trans_le hD
  let K := ((3 + h : ℕ) : ℝ) * L * (δ / 2 * (4 * D))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨ρ, C, hρ, hC, HH⟩ := quartic_rotated_inverse h hK
  refine ⟨min R ρ, C, lt_min hR hρ, hC, ?_⟩
  intro d hd a B t H J M Q V ha p U F P S ha₁ hp i T U' E' I'
  have hentry (s k : Fin (3 + h)) : |(E'.trans U') (Pi.single k 1) s| ≤ K := by
    let x : Fin (3 + h) → ℝ := Pi.single k 1
    have hblock := coordinateFlagFrame_bound _ (sampledBlockFrame_bound ha (half_pos hδ) hD S.N S.hard_bound) x
    have hx : ‖x‖ = 1 := by simp [x, Pi.norm_single]
    rw [hx, mul_one] at hblock
    have hB : ‖E' x‖ ≤ δ / 2 * (4 * D) := hblock.trans (by
      nlinarith only [mul_le_mul_of_nonneg_left ha₁ (by positivity : 0 ≤ δ / 2 * (4 * D))])
    exact (norm_le_pi_norm (U' (E' x)) s).trans ((real_frame_parameter_bound p U' (HU i p U hp) _).trans
      (mul_le_mul_of_nonneg_left hB (by positivity)))
  exact HH hd hR i p _ _ S.I hentry (quartic_rotated_physical_frame T U ha.ne' hδ.ne' S.N)
    S.inverse S.inverse_analytic

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
