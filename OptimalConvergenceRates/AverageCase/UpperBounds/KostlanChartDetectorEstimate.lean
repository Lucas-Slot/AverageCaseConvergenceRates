import OptimalConvergenceRates.AverageCase.UpperBounds.KostlanChartPointEstimate

/-!
# Expected concrete Kostlan chart detector bounds

Tonelli integration of the uniform fixed-point estimate cancels the detector scale to the
dimension power and leaves the quadratic small-Hessian factor.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan

theorem measurable_uncurry_weightedChartPoint
    {d D q : ℕ} (sign eta eps : ℝ) :
    Measurable (Function.uncurry
      (fun G : Form (d + 1) D ↦ fun u : Fin d → ℝ ↦
        weightedChartPoint q sign eta eps u G)) := by
  unfold weightedChartPoint Function.uncurry
  apply (ENNReal.measurable_ofReal.comp
    (Form.measurable_bwNorm.comp measurable_fst |>.pow_const q)).mul
  apply Measurable.ite
  · exact (measurableSet_lt
      (continuous_euclideanNorm.measurable.comp
        ((continuous_chartGradient sign).comp
          (continuous_fst.prodMk continuous_snd) |>.measurable))
      measurable_const).inter
      (measurableSet_lt
        ((continuous_chartMinStretch sign).comp
          (continuous_fst.prodMk continuous_snd) |>.measurable)
        measurable_const)
  · exact ENNReal.measurable_ofReal.comp
      ((continuous_chartJacobian sign).comp
        (continuous_fst.prodMk continuous_snd) |>.measurable)
  · exact measurable_const

theorem weighted_chartDetector_eq_lintegral_point
    {d D q : ℕ} (sign eta eps : ℝ) (G : Form (d + 1) D) :
    ENNReal.ofReal (G.bwNorm ^ q) *
        regularZeroDetector (chartGradient sign G) (chartJacobian sign G)
          (chartMinStretch sign G) eta eps =
      ENNReal.ofReal (eta⁻¹ ^ d) *
        ∫⁻ u in {u : Fin d → ℝ | euclideanNorm u < 2},
          weightedChartPoint q sign eta eps u G := by
  unfold regularZeroDetector weightedChartPoint
  rw [lintegral_const_mul]
  · ac_rfl
  · apply Measurable.ite
    · exact (measurableSet_lt
        (continuous_euclideanNorm.measurable.comp
          ((continuous_chartGradient sign).comp
            (continuous_const.prodMk continuous_id) |>.measurable))
        measurable_const).inter
        (measurableSet_lt
          ((continuous_chartMinStretch sign).comp
            (continuous_const.prodMk continuous_id) |>.measurable)
          measurable_const)
    · exact ENNReal.measurable_ofReal.comp
        ((continuous_chartJacobian sign).comp
          (continuous_const.prodMk continuous_id) |>.measurable)
    · exact measurable_const


theorem exists_expected_weighted_chartDetector_le
    {d D q : ℕ} (hd : 0 < d) (hD : 2 ≤ D) (hEven : Even D)
    {sign : ℝ} (hsign : sign ^ 2 = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ eta eps : ℝ,
      0 < eta → eta ≤ 1 → 0 < eps → eps ≤ 1 / 16 →
      (∫⁻ G, ENNReal.ofReal (G.bwNorm ^ q) *
        regularZeroDetector (chartGradient sign G) (chartJacobian sign G)
          (chartMinStretch sign G) eta eps ∂(law (d + 1) D)) ≤
        ENNReal.ofReal (C * eps ^ 2) := by
  obtain ⟨C0, hC0pos, hpoint⟩ :=
    exists_weightedChartPoint_lintegral_le hd hD hEven hsign (q := q)
  let S : Set (Fin d → ℝ) := {u | euclideanNorm u < 2}
  let V : ENNReal := volume S
  have hSmeas : MeasurableSet S := by
    dsimp [S]
    exact measurableSet_lt continuous_euclideanNorm.measurable measurable_const
  have hSsubset : S ⊆ Metric.closedBall (0 : Fin d → ℝ) 2 := by
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [Pi.norm_def, ← NNReal.coe_ofNat, NNReal.coe_le_coe, Finset.sup_le_iff]
    intro i _hi
    change ‖u i‖ ≤ (2 : ℝ)
    simpa [Real.norm_eq_abs] using
      abs_apply_le_of_euclideanNorm_le (le_of_lt hu) i
  have hVtop : V < ⊤ := by
    dsimp [V]
    exact lt_of_le_of_lt (measure_mono hSsubset) measure_closedBall_lt_top
  let C : ℝ := C0 * (V.toReal + 1)
  have hCpos : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨C, hCpos, ?_⟩
  intro eta eps heta heta_one heps heps_small
  let W : Form (d + 1) D → (Fin d → ℝ) → ENNReal :=
    fun G u ↦ weightedChartPoint q sign eta eps u G
  have hW : Measurable (Function.uncurry W) :=
    measurable_uncurry_weightedChartPoint sign eta eps
  have hinner : Measurable (fun G ↦ ∫⁻ u in S, W G u ∂volume) := by
    exact hW.lintegral_prod_right
  have hswap :
      (∫⁻ G, (∫⁻ u in S, W G u ∂volume) ∂(law (d + 1) D)) =
        ∫⁻ u in S, (∫⁻ G, W G u ∂(law (d + 1) D)) ∂volume := by
    exact lintegral_lintegral_swap
      (μ := law (d + 1) D) (ν := volume.restrict S) hW.aemeasurable
  have hVbound : V ≤ ENNReal.ofReal (V.toReal + 1) := by
    calc
      V = ENNReal.ofReal V.toReal := (ENNReal.ofReal_toReal hVtop.ne).symm
      _ ≤ ENNReal.ofReal (V.toReal + 1) :=
        ENNReal.ofReal_le_ofReal (by linarith)
  calc
    (∫⁻ G, ENNReal.ofReal (G.bwNorm ^ q) *
        regularZeroDetector (chartGradient sign G) (chartJacobian sign G)
          (chartMinStretch sign G) eta eps ∂(law (d + 1) D)) =
      ∫⁻ G, ENNReal.ofReal (eta⁻¹ ^ d) *
        (∫⁻ u in S, W G u ∂volume) ∂(law (d + 1) D) := by
          apply lintegral_congr
          intro G
          simpa [S, W] using
            weighted_chartDetector_eq_lintegral_point
              (q := q) sign eta eps G
    _ = ENNReal.ofReal (eta⁻¹ ^ d) *
        (∫⁻ G, (∫⁻ u in S, W G u ∂volume) ∂(law (d + 1) D)) := by
          rw [lintegral_const_mul _ hinner]
    _ = ENNReal.ofReal (eta⁻¹ ^ d) *
        (∫⁻ u in S, (∫⁻ G, W G u ∂(law (d + 1) D)) ∂volume) := by rw [hswap]
    _ ≤ ENNReal.ofReal (eta⁻¹ ^ d) *
        (∫⁻ _u in S, ENNReal.ofReal (C0 * eta ^ d * eps ^ 2) ∂volume) := by
          exact mul_le_mul le_rfl
            (setLIntegral_mono measurable_const (fun u hu ↦
              hpoint u hu eta eps heta heta_one heps heps_small))
            bot_le bot_le
    _ = ENNReal.ofReal (eta⁻¹ ^ d) *
        (ENNReal.ofReal (C0 * eta ^ d * eps ^ 2) * V) := by
          rw [setLIntegral_const]
    _ ≤ ENNReal.ofReal (eta⁻¹ ^ d) *
        (ENNReal.ofReal (C0 * eta ^ d * eps ^ 2) *
          ENNReal.ofReal (V.toReal + 1)) := by
          exact mul_le_mul le_rfl
            (mul_le_mul le_rfl hVbound bot_le bot_le) bot_le bot_le
    _ = ENNReal.ofReal (C * eps ^ 2) := by
      have hinv0 : 0 ≤ eta⁻¹ ^ d := pow_nonneg (inv_nonneg.mpr heta.le) d
      have hmid0 : 0 ≤ C0 * eta ^ d * eps ^ 2 := by positivity
      rw [← ENNReal.ofReal_mul hmid0, ← ENNReal.ofReal_mul hinv0]
      congr 1
      dsimp [C]
      field_simp [ne_of_gt heta]
      rw [← mul_pow, one_div, inv_mul_cancel₀ (ne_of_gt heta), one_pow]

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
