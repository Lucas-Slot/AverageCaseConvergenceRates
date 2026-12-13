import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.QuarticRotatedResidual
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedSampledQuarticRow
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledTrueQuarticBins

/-! Identification of the normalized five quartic coefficients on a rotated sampled flag.
The contraction divides the raw fourth row by four, so lowering the dyadic amplitude by
two bins recovers exactly the chart used by the shell reduction. -/

noncomputable section

open Set Metric Complex
open OptimalConvergenceRates.AverageCase.Kostlan

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem binaryQuarticValue_smul (q : Fin 5 → ℝ) (s x y : ℝ) :
    binaryQuarticValue (s • q) x y = s * binaryQuarticValue q x y := by
  simp [binaryQuarticValue, smul_eq_mul]
  ring

theorem rotated_sampled_quartic_row {h d : ℕ} {a δ c B R R' t H J M Q V : ℝ}
    {ha : 0 < a} {hδ : 0 < δ} {x : Fin (3 + h) → ℝ} {U : ChartFrame (3 + h)}
    {F : Form ((3 + h) + 1) (2 * d)} {P : StoppingInput (3 + h)}
    (S : SampledPlanarResidual F x U P a δ ha hδ c B R t H J M Q V) (ht : 0 < t) (i : Fin 5)
    (S' : SampledPlanarResidual F x ((softFlagRotation h (quarticTestRotation i)).trans U) P a (δ / 2)
      ha (half_pos hδ) c B R' t (2 * H) (2 * J) (4 * M) (4 * Q) (4 * V))
    (hb : S'.b = fun z ↦ 4 * S.b (quarticSoftMap (quarticTestRotation i) z)) :
    (movingRealRows (realChartValue S'.b) 0).2.2 =
      (1 / 4 : ℝ) • realQuarticAxisRow (movingRealRows (realChartValue S.b) 0).2.2 (quarticTestAxis i) := by
  let T := quarticTestRotation i
  let L := quarticSoftMap T
  obtain ⟨p, hp⟩ := S.analytic_section 0 (mem_ball_self ht)
  let p' := (4 : ℂ) • p.compContinuousLinearMap L
  have hp' : HasFPowerSeriesAt S'.b p' 0 := by
    rw [hb]
    change HasFPowerSeriesAt ((4 : ℂ) • (S.b ∘ L)) ((4 : ℂ) • p.compContinuousLinearMap L) 0
    exact ((show HasFPowerSeriesAt S.b p (L 0) by simpa using hp).compContinuousLinearMap
      (u := L)).const_smul (c := (4 : ℂ))
  apply binaryQuarticValue_ext
  intro X Y
  let v : Fin 2 → ℝ := ![X, Y]
  rw [binaryQuarticValue_smul, realQuarticAxisRow_value]
  change binaryQuarticValue _ (v 0) (v 1) = (1 / 4 : ℝ) * binaryQuarticValue _ (T v 0) (T v 1)
  rw [sampled_fourth_directional S' ht hp', sampled_fourth_directional S ht hp]
  have hL : L (realSlice v) = ((1 / 2 : ℝ) : ℂ) • realSlice (T v) := by
    change (1 / 2 : ℂ) • complexFrame T (realSlice v) = _
    rw [complexFrame_real]
    norm_num
  change ((4 : ℂ) * p 4 (fun _ ↦ L (realSlice v))).re = _
  rw [hL, show ((4 : ℂ) * _).re = 4 * (p 4 (fun _ ↦ ((1 / 2 : ℝ) : ℂ) • realSlice (T v))).re by
    simp [Complex.mul_re]]
  change 4 * directionalCoeff p (((1 / 2 : ℝ) : ℂ) • realSlice (T v)) 4 = _
  rw [directionalCoeff_smul]
  ring

theorem rotated_sampled_signed_bin (h : ℕ) {c δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) (Z : ℝ) :
    ∃ R' > 0, ∀ {d : ℕ}, 2 ≤ d →
    ∀ {a B t H J M Q V : ℝ} {ha : 0 < a} {x : Fin (3 + h) → ℝ} {U : ChartFrame (3 + h)}
      {F : Form ((3 + h) + 1) (2 * d)} {P : StoppingInput (3 + h)}
      (S : SampledPlanarResidual F x U P a δ ha hδ c B R t H J M Q V), a ≤ 1 →
      ‖frameParameters x U‖ ≤ Z → 0 < t → 0 ≤ J → 0 ≤ M → ∀ i : Fin 5,
      let T := quarticTestRotation i
      ∃ S' : SampledPlanarResidual F x ((softFlagRotation h T).trans U) P a (δ / 2) ha (half_pos hδ)
          c B R' t (2 * H) (2 * J) (4 * M) (4 * Q) (4 * V),
        S'.b = (fun z ↦ 4 * S.b (quarticSoftMap T z)) ∧ ∀ {r j : ℝ}, (hr : 0 < r) → (hj : 0 < j) →
        ∀ (m : ℤ) (e : ℝ), (movingRealRows (realChartValue (S'.signedProfile hr hj ((2 : ℝ)^(m - 2)) e)) 0).2.2 =
          shearBinQuartic (realQuarticAxisRow (movingRealRows (realChartValue S.b) 0).2.2 (quarticTestAxis i))
            ((2 : ℝ)^m) j e := by
  obtain ⟨R', hR', H⟩ := sampled_rotated_quartic h (c := c) hδ hR Z
  refine ⟨R', hR', ?_⟩
  intro d hd a B t H₀ J M Q V ha x U F P S ha₁ hU ht hJ hM i T
  obtain ⟨S', hS'⟩ := H hd S ha₁ hU hJ hM i
  refine ⟨S', hS', ?_⟩
  intro r j hr hj m e
  have hA : 0 < (2 : ℝ)^m := by positivity
  have hA' : 0 < (2 : ℝ)^(m - 2) := by positivity
  rw [S'.signed_quartic_row hr hj hA' e ht, rotated_sampled_quartic_row S ht i S' hS']
  apply binaryQuarticValue_ext
  intro X Y
  rw [shearBinQuartic_value _ hA' hj, shearBinQuartic_value _ hA hj, binaryQuarticValue_smul,
    zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
  norm_num
  ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
