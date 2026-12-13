import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledBlockFrame
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StoppedFlagGeometry

/-! Bounds on the original projective Taylor frame and on its physically
rescaled tilt map. The Jacobian estimate uses the original frame and
the analytic inverse uses only the forward bound of the rescaled map. -/

noncomputable section
open Set Metric
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem coordinateFlagFrame_bound {h : ℕ} (K : (FlagAxis h → ℝ) ≃ₗ[ℝ] (FlagAxis h → ℝ)) {D : ℝ}
    (hK : ∀ v, ‖K v‖ ≤ D*‖v‖) (v : Fin (3+h) → ℝ) : ‖coordinateFlagFrame K v‖ ≤ D*‖v‖ := by
  let w := (reindexFlag h).symm v
  have he : v = reindexFlag h w := ((reindexFlag h).apply_symm_apply _).symm
  rw [he,coordinateFlagFrame_reindex,norm_reindexFlag,norm_reindexFlag]
  exact hK w

theorem sampled_physical_frame_bounds {h : ℕ} {a δ H L X : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (hδ : 0 < δ) (hH : 1 ≤ H) (hL : 1 ≤ L) {p : Fin (3+h) → ℝ} (hp : ‖p‖ ≤ X)
    (W : RealFrame (3+h)) (hw : ∀ v, ‖W v‖ ≤ L*‖v‖) (hw' : ∀ v, ‖W.symm v‖ ≤ L*‖v‖)
    (K : (FlagAxis h → ℝ) ≃ₗ[ℝ] (FlagAxis h → ℝ)) (hK : ∀ v, ‖K v‖ ≤ ‖v‖)
    (hK' : ∀ v, ‖K.symm v‖ ≤ 4*‖v‖)
    (J : (HardFlagAxis h → ℝ) ≃ₗ[ℝ] (HardFlagAxis h → ℝ)) (hJ : ∀ v, ‖J v‖ ≤ 4*H*a*‖v‖) :
    let U := (coordinateFlagFrame K).trans W
    let T := coordinateFlagFrame (sampledBlockFrame a δ ha.ne' hδ.ne' J)
    ‖frameParameters p U‖ ≤ max (max X (4*L*X)) (4*L) ∧
      ∀ i j, |(T.trans U) (Pi.single j 1) i| ≤ L*δ*(4*H) := by
  intro U T
  have hL₀ := zero_le_one.trans hL
  have hH₀ := zero_le_one.trans hH
  have hX : 0 ≤ X := (norm_nonneg _).trans hp
  have h' (v) : ‖U v‖ ≤ L*‖v‖ := (hw _).trans (mul_le_mul_of_nonneg_left
    (by simpa using coordinateFlagFrame_bound K (D := 1) (fun u ↦ by simpa using hK u) v) hL₀)
  have he : (coordinateFlagFrame K).symm = coordinateFlagFrame K.symm := rfl
  have h'' (v) : ‖U.symm v‖ ≤ (4*L)*‖v‖ := by
    change ‖(coordinateFlagFrame K).symm (W.symm v)‖ ≤ _
    rw [he]
    apply (coordinateFlagFrame_bound K.symm hK' _).trans
    exact (mul_le_mul_of_nonneg_left (hw' v) (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (mul_assoc ..).symm
  let B := max (max X (4*L*X)) (4*L)
  have hBX : X ≤ B := (le_max_left ..).trans (le_max_left ..)
  have hB : 0 ≤ B := hX.trans hBX
  have hBL : 4*L ≤ B := le_max_right ..
  have hBU : L ≤ B := (by linarith : L ≤ 4*L).trans hBL
  constructor
  · change max (max ‖p‖ ‖fun i j ↦ U (Pi.single j 1) i‖)
      (max ‖-(U.symm p)‖ ‖fun i j ↦ U.symm (Pi.single j 1) i‖) ≤ B
    refine max_le (max_le (hp.trans hBX) ?_) (max_le ?_ ?_)
    · apply (pi_norm_le_iff_of_nonneg hB).mpr
      intro i
      exact (pi_norm_le_iff_of_nonneg hB).mpr fun j ↦ (norm_le_pi_norm _ i).trans
        ((by simpa [Pi.norm_single] using h' (Pi.single j (1 : ℝ))) : ‖U (Pi.single j 1)‖ ≤ L) |>.trans hBU
    · rw [norm_neg]
      exact (h'' p).trans ((mul_le_mul_of_nonneg_left hp (by positivity)).trans ((le_max_right ..).trans (le_max_left ..)))
    · apply (pi_norm_le_iff_of_nonneg hB).mpr
      intro i
      exact (pi_norm_le_iff_of_nonneg hB).mpr fun j ↦ (norm_le_pi_norm _ i).trans
        ((by simpa [Pi.norm_single] using h'' (Pi.single j (1 : ℝ))) : ‖U.symm (Pi.single j 1)‖ ≤ 4*L) |>.trans hBL
  · intro i j
    let v : Fin (3+h) → ℝ := Pi.single j 1
    have hT := coordinateFlagFrame_bound _ (sampledBlockFrame_bound ha hδ hH J hJ) v
    have hnorm : ‖v‖ = 1 := by simp [v,Pi.norm_single]
    rw [hnorm,mul_one] at hT
    apply (norm_le_pi_norm (U (T v)) i).trans ((h' _).trans _)
    apply (mul_le_mul_of_nonneg_left hT hL₀).trans
    have hh := mul_le_of_le_one_right (by positivity : 0 ≤ 4*H) ha'
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh hδ.le) hL₀).trans_eq (mul_assoc ..).symm

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
