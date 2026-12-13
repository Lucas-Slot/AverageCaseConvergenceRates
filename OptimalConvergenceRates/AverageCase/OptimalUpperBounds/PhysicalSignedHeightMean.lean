import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RawSignedHeightMean
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledObservationDomain
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalObservationDomain

/-! # The signed density bound on a measurable set containing the sampled forms

All cutoffs and comparison constants are chosen before the radius shell, flag,
and sampled form. The same raw observation both computes the stopped Taylor rows
and admits a fourteen-dimensional density estimate on the physical test domain. -/

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem physical_signed_height_mean (h d : ℕ) (hd : 4 ≤ 2 * d)
    {δ c R t H J M X : ℝ} (hδ : 0 < δ) (hR : 0 < R) (ht : 0 < t) (hH : 0 < H)
    (hJ : 0 ≤ J) (hM : 0 ≤ M) (hX : 0 ≤ X) (Z V : ℝ) :
    ∃ K s R₀ k η D : ℝ, 0 < K ∧ 0 < s ∧ 0 < R₀ ∧ 0 < k ∧ 0 < η ∧ 0 < D ∧
    ∀ {l r j A L : ℝ}, 0 < l → 2 * l ≤ 1 → (hr : 0 < r) → r ≤ 1 / 2 →
      (hj : 0 < j) → 0 < A → 0 < L → ∀ e : ℝ, r / l ≤ η →
      r / (l * j) * (1 + j + |e|) * (X + 5) ≤ η →
      ∀ (p : Fin (3 + h) → ℝ) (U : ChartFrame (3 + h)), ‖frameParameters p U‖ ≤ Z →
      let E := physicalObservationDomain (d := d) p U hδ.ne' r l
        (4 * max 1 (Real.sqrt ((3 / 4 : ℝ) * c))⁻¹) K s M V
      let obs (F : Form ((3 + h) + 1) (2 * d)) := rawSignedObservation hd p U F r δ j A e
        (δ * l * R₀) (δ ^ 2 * l ^ 4 * k ^ 2 / 2) L
      MeasurableSet E ∧
      (∀ {F : Form ((3 + h) + 1) (2 * d)} {P : StoppingInput (3 + h)} {a B Q : ℝ}
        {ha : 0 < a} (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V),
        P.r = r → l ≤ a → a ≤ 2 * l → F ∈ E ∧
        ∀ q y : Fin 2 → ℝ, ‖q + L • y‖ ≤ X → obs F (q + L • y) = S.signedWellObservation hd hj A e L q y) ∧
      ∀ q y : Fin 2 → ℝ, ‖q + L • y‖ ≤ X →
      ∀ w : SignedJointOutput h hd → ℝ≥0∞, Measurable w →
      (∫⁻ F in E, w (obs F (q + L • y)) ∂law ((3 + h) + 1) (2 * d)) ≤
        signedJointDensity D δ r j A L * ∫⁻ v, w v := by
  obtain ⟨K, s, hK, hs, _, hsource⟩ := sampled_observation_domain h (c := c) (Z := Z) hδ ht
  obtain ⟨R', t', H', J', ε, hR', ht', hH', hJ', hε, hsection⟩ :=
    physicalObservationDomain_sections h hK.le hs hM
  let R₀ := min R R'
  let k := min (R₀ / 16) (min (min t t' / 2) (min H H' / 4))
  have hR₀ : 0 < R₀ := lt_min hR hR'
  have ht₀ := lt_min ht ht'
  have hH₀ := lt_min hH hH'
  have hk : 0 < k := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hkR : 16 * k ≤ R₀ := by
    linarith only [min_le_left (R₀ / 16) (min (min t t' / 2) (min H H' / 4))]
  have hkt : k < min t t' := ((min_le_right ..).trans (min_le_left ..)).trans_lt (half_lt_self ht₀)
  have hkH : k < min H H' / 2 :=
    ((min_le_right ..).trans (min_le_right ..)).trans_lt (by linarith only [hH₀] : min H H' / 4 < min H H' / 2)
  obtain ⟨η₀, hη₀, hobs⟩ := signed_observation_at_cutoff h (t := t) (H := H) hR₀ hJ hk hkR
    (hkt.trans_le (min_le_left t t')) (hkH.trans_le (div_le_div_of_nonneg_right
      (min_le_left H H') (by norm_num)))
  obtain ⟨η₁, D, hη₁, hD, hmean⟩ := raw_signed_height_mean h d hd (c := c) (B := 1) (Q := 1)
    (V := V) hδ hR₀ ht' hH' hJ' hM hX Z hk hkR (hkt.trans_le (min_le_right ..))
    (hkH.trans_le (div_le_div_of_nonneg_right (min_le_right H H') (by norm_num)))
  let η := min ε (min η₀ η₁)
  refine ⟨K, s, R₀, k, η, D, hK, hs, hR₀, hk, lt_min hε (lt_min hη₀ hη₁), hD, ?_⟩
  intro l r j A L hl hl₁ hr hr₁ hj hA hL e hσ hscale p U hp E obs
  have h₀ : η ≤ η₀ := (min_le_right ..).trans (min_le_left ..)
  have h₁ : η ≤ η₁ := (min_le_right ..).trans (min_le_right ..)
  have hE := measurableSet_physicalObservationDomain (d := d) p U hδ.ne' hr.le hl
    (4 * max 1 (Real.sqrt ((3 / 4 : ℝ) * c))⁻¹) K s M V
  refine ⟨hE, ?_, ?_⟩
  · intro F P a B Q ha S hPr hla hal
    subst r
    refine ⟨hsource S (hal.trans hl₁) hp hla hal, ?_⟩
    have he := hobs hd (S.restrictInverseRadius (min_le_left R R')) hj hA hL hl hla hal hX e
      (hσ.trans h₀) (hscale.trans h₀)
    exact he
  · apply hmean hl hr hj hA hL e (hσ.trans h₁) (hscale.trans h₁) p U hp E hE
    intro F hF
    obtain ⟨a, ha, P, hla, hal, hPr, ⟨S⟩⟩ := hsection (by omega) hr hr₁ hl hδ
      (B := 1) (Q := 1) zero_le_one p U F (hσ.trans (min_le_left ..)) hF
    exact ⟨P, a, ha, hPr, hla, hal, hal.trans hl₁, ⟨S.restrictInverseRadius (min_le_right ..)⟩⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
