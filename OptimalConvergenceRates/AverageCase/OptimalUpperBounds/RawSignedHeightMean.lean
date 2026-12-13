import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.UniformSignedObservation
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedJointHeightMean

/-! # Gaussian comparison for signed observations of the original form

At a fixed center the fourteen raw observations have the signed joint density bound
on any measurable set admitting a comparison section on the radius shell.
The cutoffs are uniform over all forms and centers in that shell. -/

noncomputable section

open Set Metric MeasureTheory Filter
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

set_option maxHeartbeats 300000 in

theorem raw_signed_height_mean (h d : ℕ) (hd : 4 ≤ 2 * d) {c B R t H J M Q V δ X k : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (ht : 0 < t) (hH : 0 < H) (hJ : 0 ≤ J) (hM : 0 ≤ M)
    (hX : 0 ≤ X) (Z₀ : ℝ) (hk : 0 < k) (hkR : 16 * k ≤ R) (hkt : k < t) (hkH : k < H / 2) :
    ∃ η D : ℝ, 0 < η ∧ 0 < D ∧ ∀ {l r j A L : ℝ},
      0 < l → (hr : 0 < r) → (hj : 0 < j) → 0 < A → 0 < L →
      ∀ e : ℝ, r / l ≤ η → r / (l * j) * (1 + j + |e|) * (X + 5) ≤ η →
      ∀ (p : Fin (3 + h) → ℝ) (U : ChartFrame (3 + h)), ‖frameParameters p U‖ ≤ Z₀ →
      ∀ E : Set (Form ((3 + h) + 1) (2 * d)), MeasurableSet E →
      (∀ F ∈ E, ∃ (P : StoppingInput (3 + h)) (a : ℝ) (ha : 0 < a),
        P.r = r ∧ l ≤ a ∧ a ≤ 2 * l ∧ a ≤ 1 ∧
        Nonempty (SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)) →
      ∀ q y : Fin 2 → ℝ, ‖q + L • y‖ ≤ X →
      ∀ w : SignedJointOutput h hd → ℝ≥0∞, Measurable w →
      (∫⁻ F in E, w (rawSignedObservation hd p U F r δ j A e (δ * l * R)
        (δ ^ 2 * l ^ 4 * k ^ 2 / 2) L (q + L • y)) ∂law ((3 + h) + 1) (2 * d)) ≤
        signedJointDensity D δ r j A L * ∫⁻ v, w v := by
  obtain ⟨η₁, D, hη₁, hD, hmean⟩ := signed_joint_height_mean (c := c) (B := B) (Q := Q)
    (V := V) h d hd hδ hR ht hH hJ hM hX Z₀
  obtain ⟨η₂, hη₂, hobs⟩ := signed_observation_at_cutoff h hR hJ hk hkR hkt hkH
  refine ⟨min η₁ η₂, D, lt_min hη₁ hη₂, hD, ?_⟩
  intro l r j A L hl hr hj hA hL e hσ hscale p U hp E hE hex q y hxy w hw
  let i := slopeIndexEquiv (by omega : 1 ≤ 2 * d) (softFlagEmbedding h)
  let coord := fullTaylorCoordinates (d := d) p U
  let split := splitTiltJet i
  let inv z := coord.symm (split.symm z)
  have hi : Measurable inv := coord.symm.toLinearMap.continuous_of_finiteDimensional.measurable.comp
    split.symm.measurable

  let x := q + L • y
  let obs (F : Form ((3 + h) + 1) (2 * d)) :=
    rawSignedObservation hd p U F r δ j A e (δ * l * R) (δ ^ 2 * l ^ 4 * k ^ 2 / 2) L x
  have ho := (measurable_rawSignedObservation hd p U r δ j A e (δ * l * R)
    (δ ^ 2 * l ^ 4 * k ^ 2 / 2) L).comp (measurable_prodMk_right (α := Form ((3 + h) + 1) (2 * d)) (y := x))
  change Measurable obs at ho
  let weight := E.indicator (fun F ↦ w (obs F))
  have hm : Measurable (fun z ↦ weight (inv z)) := ((hw.comp ho).indicator hE).comp hi
  have hcomp (F) : inv (split (projectiveTaylorBlock le_rfl p U F)) = F := by
    rw [← fullTaylorCoordinates_apply]
    exact (congrArg coord.symm (split.symm_apply_apply _)).trans (coord.symm_apply_apply _)

  have hh := hmean hl hr hj hA hL e (hσ.trans (min_le_left ..)) (hscale.trans (min_le_left ..))
    p U hp x q y hxy hxy (fun z ↦ weight (inv z)) w hm hw (by
      intro z hz
      have hzE : inv z ∈ E := by
        by_contra hn
        exact hz (indicator_of_notMem hn _)

      obtain ⟨P, a, ha, hPr, hla, hal, ha₁, ⟨S⟩⟩ := hex _ hzE
      subst r
      refine ⟨inv z, P, a, ha, S, ?_, rfl, hla, hal, ha₁, ?_⟩
      · rw [← fullTaylorCoordinates_apply]
        exact (congrArg split (coord.apply_symm_apply _)).trans (split.apply_symm_apply _)
      · change weight (inv z) ≤ w (S.signedWellObservation hd hj A e L q y)
        rw [show weight (inv z) = w (obs (inv z)) from indicator_of_mem hzE _]
        exact le_of_eq (congrArg w (hobs hd S hj hA hL hl hla hal hX e
          (hσ.trans (min_le_right ..)) (hscale.trans (min_le_right ..)) q y hxy)))
  change (∫⁻ F, weight (inv (split (projectiveTaylorBlock le_rfl p U F))) ∂_) ≤ _ at hh

  simp only [hcomp] at hh
  simpa only [weight, lintegral_indicator hE] using hh

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
