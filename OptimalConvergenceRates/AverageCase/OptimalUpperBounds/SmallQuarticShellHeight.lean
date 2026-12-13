import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.MovingPhysicalSignedHeightMean
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SmallQuarticFlagWindow
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SmallQuarticStop
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ProjectiveStoppingHeights

/-! A small true quartic contributes at most order `r^32` to one stopping shell.
Both real slopes are observed along with the nonlinear Taylor coefficients. Their joint
density pays for the full height ceiling `Y * r^4` on this branch. -/

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private theorem unit_chart_observation_mem {h d : ℕ} (hd : 4 ≤ 2 * d)
    {a δ c B R t H J M Q V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
    {p : Fin (3 + h) → ℝ} {U : ChartFrame (3 + h)} {F : Form ((3 + h) + 1) (2 * d)}
    {P : StoppingInput (3 + h)} (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
    {Y : Set (slopeJetRemainder hd (softFlagEmbedding h) → ℝ)} {A D : ℝ}
    (hy : (slopeNonlinearBlocks hd p U F).2 ∈ Y) :
    let f := S.signedProfile P.threshold_pos zero_lt_one A 0
    (∀ i, |(binaryComplexRow i f 0).re| ≤ D) → (∀ i, |slopeCoefficients (realChartValue f) 0 i| ≤ D) →
      S.signedWellObservation hd zero_lt_one A 0 1 0 0 ∈
        (Y ×ˢ rectangularBox (fun _ : Fin 12 ↦ D)) ×ˢ rectangularBox (fun _ : Fin 2 ↦ D) := by
  intro f hrow hslope
  have hz : realSlice (0 : Fin 2 → ℝ) = 0 := by ext i; simp [realSlice]
  have hm : microProfile (realChartValue f) 0 1 = realChartValue f := by
    funext y
    simp [microProfile]
  refine ⟨⟨hy, ?_⟩, ?_⟩
  · change (fun i ↦ (binaryComplexRow i f (realSlice (0 + (1 : ℝ) • 0))).re) ∈ _
    simp only [smul_zero, zero_add, hz]
    exact ⟨fun i ↦ (abs_le.mp (hrow i)).1, fun i ↦ (abs_le.mp (hrow i)).2⟩
  · change slopeCoefficients (microProfile (realChartValue f) 0 1) 0 ∈ _
    rw [hm]
    exact ⟨fun i ↦ (abs_le.mp (hslope i)).1, fun i ↦ (abs_le.mp (hslope i)).2⟩

private theorem small_quartic_shell_scale (h : ℕ) {δ r l k Y D b : ℝ}
    (hδ : 0 < δ) (hr : 0 < r) (hl : 0 < l) (hk : 0 ≤ k) (hY : 0 ≤ Y) (hD : 0 ≤ D) (hb : 0 ≤ b) :
    signedJointDensity k δ r 1 (r / l) 1 * (ENNReal.ofReal (Y * r ^ 4) *
      (ENNReal.ofReal (D * r ^ (4 + 4 * h) * l ^ (11 + h)) * ENNReal.ofReal ((2 * b) ^ 12) *
        ENNReal.ofReal ((2 * b) ^ 2))) =
      ENNReal.ofReal ((k * ((2 ^ 12 * δ ^ 14)⁻¹ * 2) * (δ ^ 2 / 4) * Y * D * (2 * b) ^ 14) *
        (r ^ (6 + 4 * h) * l ^ h / l ^ 3) * r ^ 32) := by
  unfold signedJointDensity
  rw [← ENNReal.ofReal_ofNat (n := 2)]
  repeat rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [pow_add r 4, pow_add l 11, pow_add r 6]
  field_simp
  <;> ring

set_option maxHeartbeats 1000000 in
/-- Uniform height majorant for the small-quartic alternative at a moving sampled flag. -/
theorem small_quartic_shell_height (h d : ℕ) (hd : 4 ≤ 2 * d)
    {δ c R t H J M Q W C₀ Y : ℝ} (hδ : 0 < δ) (hR : 0 < R) (ht : 0 < t)
    (hH : 0 < H) (hJ : 0 ≤ J) (hM : 0 ≤ M) (hQ : 0 ≤ Q) (hW : 0 ≤ W)
    (hC₀ : 0 ≤ C₀) (hY : 0 ≤ Y) (Z V : ℝ) :
    ∃ B₀ ε D : ℝ, 0 < B₀ ∧ 0 < ε ∧ 0 ≤ D ∧
    ∀ {l r : ℝ}, 0 < l → 2 * l ≤ 1 → 0 < r → r ≤ 1 / 2 → r / l ≤ ε →
    ∀ {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ) [SFinite ν] {T : Set Θ}, MeasurableSet T →
    ∀ p : Θ → AffineParameters (3 + h), Measurable p →
    (∀ θ ∈ T, ∃ U : ChartFrame (3 + h), p θ = (frameParameters (p θ).1 U).1 ∧
      ‖frameParameters (p θ).1 U‖ ≤ Z) →
    ∃ g : Form ((3 + h) + 1) (2 * d) × Θ → ℝ≥0∞, Measurable g ∧
      (∫⁻ z, g z ∂(law ((3 + h) + 1) (2 * d)).prod ν) ≤
        ν T * ENNReal.ofReal (D * (r ^ (6 + 4 * h) * l ^ h / l ^ 3) * r ^ 32) ∧
      ∀ θ ∈ T, ∀ U : ChartFrame (3 + h), p θ = (frameParameters (p θ).1 U).1 →
        ‖frameParameters (p θ).1 U‖ ≤ Z →
        ∀ {F : Form ((3 + h) + 1) (2 * d)} {P : StoppingInput (3 + h)} {a B : ℝ}
          {ha : 0 < a} (S : SampledPlanarResidual F (p θ).1 U P a δ ha hδ c B R t H J M Q V),
          P.r = r → l ≤ a → a ≤ 2 * l → ‖F‖ ≤ Z →
          (∀ i : DerivativeSlot h, |projectiveTaylorBlock (by omega : 3 ≤ 2 * d) (p θ).1 U F
            (derivativeSlotEmbedding (by omega) i)| ≤ C₀ * jetWidth r a (slotKind i)) →
          ∀ q : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ, HasFPowerSeriesAt S.b q 0 →
          (∀ v : Fin 2 → ℝ, ‖v‖ ≤ 1 → |directionalCoeff q (realSlice v) 4| ≤ W * (r / l)) →
          ENNReal.ofReal (Y * r ^ 4) ≤ g (F, θ) ∨
            chartCertificate P.f (pathRadiusFraction c (3 + h) * r) 0
              (max (2 * B) (δ ^ 2 / 2 * max (M * B₀) (2 * H ^ 2))) (3 + 2 * (1 + h)^2 + ((3 + h) - 2)) := by
  classical
  obtain ⟨B₀, ε, b, hB₀, hε, hb, Hstop⟩ := small_quartic_stop_with_slopes hM ht hQ hW
  obtain ⟨D, hD, Hraw⟩ := small_quartic_flag_window h d hd Z hC₀
  obtain ⟨K, s, R₀, k, η, J₀, _, _, _, _, hη, hJ₀, Hmean⟩ :=
    moving_physical_signed_height_mean h d hd (c := c) hδ hR ht hH hJ hM (X := 0) le_rfl Z V
  let C := J₀ * ((2 ^ 12 * δ ^ 14)⁻¹ * 2) * (δ ^ 2 / 4) * Y * D * (2 * b) ^ 14
  refine ⟨B₀, min ε (η / 10), C, hB₀, lt_min hε (by positivity), by dsimp [C]; positivity, ?_⟩
  intro l r hl hl₁ hr hr₁ hsmall Θ _ ν _ T hT p hp hframe
  let A := r / l
  have hA : 0 < A := div_pos hr hl
  have hη' : A ≤ η / 10 := hsmall.trans (min_le_right ..)
  have hscale : r / (l * 1) * (1 + 1 + |(0 : ℝ)|) * (0 + 5) ≤ η := by
    simp only [mul_one, abs_zero, add_zero, zero_add]
    change A * (1 + 1) * 5 ≤ η
    linarith only [hη']
  obtain ⟨Yraw, hraw, hvol, hsource⟩ := Hraw hr.le (by linarith only [hr₁]) hl.le
  let E := sampledPhysicalObservationSet (d := d) T p δ r l
    (4 * max 1 (Real.sqrt ((3 / 4 : ℝ) * c))⁻¹) K s M V
  let obs (z : Form ((3 + h) + 1) (2 * d) × Θ) := affineSignedObservation hd (z.1, p z.2)
    r δ 1 A 0 (δ * l * R₀) (δ ^ 2 * l ^ 4 * k ^ 2 / 2) 1 0
  obtain ⟨hE, hsample, hobs⟩ := Hmean hl hl₁ hr hr₁ zero_lt_one hA zero_lt_one 0
    (by linarith only [hη', hη] : r / l ≤ η) hscale ν hT p hp hframe
  let window : Set (SignedJointOutput h hd) :=
    (Yraw ×ˢ rectangularBox (fun _ : Fin 12 ↦ b)) ×ˢ rectangularBox (fun _ : Fin 2 ↦ b)
  have hwin : MeasurableSet window := (hraw.prod measurableSet_Icc).prod measurableSet_Icc
  let w := ((univ : Set Θ) ×ˢ window).indicator (fun _ ↦ ENNReal.ofReal (Y * r ^ 4))
  have hw : Measurable w := measurable_const.indicator (MeasurableSet.univ.prod hwin)
  have hargs : Measurable (fun z : Form ((3 + h) + 1) (2 * d) × Θ ↦
      ((z.1, p z.2), (0 : Fin 2 → ℝ))) :=
    (measurable_fst.prodMk (hp.comp measurable_snd)).prodMk measurable_const
  have ho := (measurable_affineSignedObservation hd r δ 1 A 0 (δ * l * R₀)
    (δ ^ 2 * l ^ 4 * k ^ 2 / 2) 1).comp hargs
  change Measurable obs at ho
  let g := E.indicator (fun z ↦ w (z.2, obs z))
  refine ⟨g, (hw.comp (measurable_snd.prodMk ho)).indicator hE, ?_, ?_⟩
  · rw [show (∫⁻ z, g z ∂(law ((3 + h) + 1) (2 * d)).prod ν) = _ from lintegral_indicator hE _]
    apply (show (∫⁻ z in E, w (z.2, obs z) ∂(law ((3 + h) + 1) (2 * d)).prod ν) ≤ _ from
      by simpa only [smul_zero, zero_add] using hobs 0 0 (by simp) w hw).trans_eq
    have hv : volume window = (ENNReal.ofReal (D * r ^ (4 + 4 * h) * l ^ (11 + h)) *
        ENNReal.ofReal ((2 * b) ^ 12)) * ENNReal.ofReal ((2 * b) ^ 2) := by
      dsimp only [window]
      rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod, hvol,
        volume_rectangularBox _ (fun _ ↦ hb.le), volume_rectangularBox _ (fun _ ↦ hb.le)]
      simp
    dsimp only [w]
    rw [lintegral_indicator_const (MeasurableSet.univ.prod hwin), Measure.prod_prod,
      Measure.restrict_apply_univ, hv]
    rw [← small_quartic_shell_scale h hδ hr hl hJ₀.le hY hD hb.le]
    ac_rfl
  · intro θ hθ U hf hZ F P a B ha S hPr hla hal hF hbox q hq hfour
    rcases Hstop S hl hr hPr hla (hsmall.trans (min_le_left ..)) q hq hfour with Hlow | ⟨m, hm, Hcert⟩
    · left
      obtain ⟨hin, hval⟩ := hsample θ hθ U hf hZ S hPr hla hal
      have he : obs (F, θ) = S.signedWellObservation hd zero_lt_one A 0 1 0 0 := by
        simpa only [smul_zero, zero_add] using hval 0 0 (by simp)
      have hentry : (θ, obs (F, θ)) ∈ (univ : Set Θ) ×ˢ window := by
        refine ⟨mem_univ _, ?_⟩
        rw [he]
        subst r
        exact unit_chart_observation_mem hd S (hsource _ U F hF hZ ha.le hal hbox) Hlow.1 Hlow.2
      rw [show g (F, θ) = w (θ, obs (F, θ)) from indicator_of_mem hin _,
        show w (θ, obs (F, θ)) = ENNReal.ofReal (Y * r ^ 4) from indicator_of_mem hentry _]
    · right
      refine ⟨0, _, le_rfl, le_rfl, by omega, Hcert.mono le_rfl (max_le_max_left _ ?_)⟩
      apply mul_le_mul_of_nonneg_right _ (le_max_of_le_right (by positivity))
      rw [inv_div]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg δ)
        (pow_le_one₀ ha.le (hal.trans hl₁))) (by norm_num)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
