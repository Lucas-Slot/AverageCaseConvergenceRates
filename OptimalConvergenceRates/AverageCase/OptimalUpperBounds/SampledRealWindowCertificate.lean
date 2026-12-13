import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledRealWindowBudget

/-! The selected disk gives the physical certificate height of the stopped form. -/

noncomputable section

open Set Metric MeasureTheory Filter
open scoped ENNReal Topology
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private abbrev Plane := Fin 2 → ℝ

/-- Either the truncation produces an exponentially small certificate, or the actual physical
height of a certificate is controlled by the measured majorant, including both grid counts. -/
def SampledPlanarResidual.selectedRealWellCertificate {h d : ℕ} {a δ c B R t H J M Q V : ℝ}
    {ha : 0 < a} {hδ : 0 < δ} {p : Fin (3 + h) → ℝ} {U : ChartFrame (3 + h)}
    {F : Form ((3 + h) + 1) (2 * d)} {P : StoppingInput (3 + h)}
    (_S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
    (j A κ G X V₀ K : ℝ) (u N : ℕ) (majorant : ℝ≥0∞) : Prop :=
  let T := K * (N + 2 : ℝ) ^ u
  let ν := a ^ 4 / (A * P.r ^ 4)
  let k := 2 / (δ ^ 2 * a ^ 4)
  let amp := δ ^ 2 / 2 * (A * P.r ^ 4)
  let Y := transverseWeightCost (2 * 8 ^ 6 * V₀) (κ / 4) (2 * (G * Q + X)) T
  chartCertificate P.f (pathRadiusFraction c (3 + h) * P.r) (amp * (T * (3/4) ^ (N+3)))
    (max (2 * B) (k⁻¹ * max (max V₀ (ν⁻¹ * (T * (384 * 9 ^ (N+4))))) (2 * H ^ 2)))
    (8 * (N+5) + 1 + 2 * (1+h)^2 + ((3+h)-2)) ∨
  ∃ g : ℝ, 0 ≤ g ∧
    (∃ m ≤ 15 + 2 * (1+h)^2 + ((3+h)-2), LocalSquareFactors P.f
      (pathRadiusFraction c (3 + h) * P.r) g (max (2 * B) (k⁻¹ * max (ν⁻¹ * Y) (2 * H ^ 2))) m) ∧
    ENNReal.ofReal (j⁻¹ ^ 2 * g) ≤ majorant

set_option maxHeartbeats 900000 in
-- Transport unfolds both the physical certificate normalization and the signed output coordinates.
/-- Transport the sample-specific shrinking disk into the observed shell, at its dyadic
endpoint. In particular the majorant applies to the height of the physical certificate. -/
theorem SampledPlanarResidual.selectedRealWellCertificate_of_depth {h d : ℕ} (hd : 2 ≤ d)
    {a δ c B R t H J M Q V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
    {p : Fin (3 + h) → ℝ} {U : ChartFrame (3 + h)} {F : Form ((3 + h) + 1) (2 * d)}
    {P : StoppingInput (3 + h)} (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
    {j α : ℝ} (hj : 0 < j) (hα : 0 < α) (b : ℝ) (two : Bool) (x : Plane) (e : Fin 2 → Plane)
    {κ γ G C₀ l w X D T₀ V₀ C K B₀ C₁ K₁ : ℝ} (u N : ℕ) (hl : 0 < l)
    (hla : l ≤ a) (hal : a ≤ 2 * l) (hC : 0 < C) (hx : ‖x‖ + 1 ≤ X)
    (ε : ℕ → ℝ) (hε₀ : Tendsto ε atTop (𝓝 0))
    (obs : Plane → SignedJointOutput h (by omega : 4 ≤ 2 * d))
    (hobs : ∀ y, ‖y‖ ≤ X → obs y = S.signedWellObservation (by omega) hj (α ^ 2) b 1 0 y)
    (majorant : ℝ≥0∞) :
    let W := sampledRealWellWindow κ γ G C₀ X D T₀ V₀ C K B₀ C₁ K₁ Q t M u N
    W.positive →
    (∀ z, SelectedRealWindowDisk (closedBall 0 X) ε
      (fun n y ↦ W.height (by omega) two p U δ P.r l α j b (ε n) y (obs y)) z → z ≤ majorant) →
    S.realWindowDepthResult hd hj (α ^ 2) b two x e κ γ G C₀ l w X D T₀ V₀ C K B₀ C₁ K₁ u N →
      S.selectedRealWellCertificate j (α ^ 2) κ G X V₀ K u N majorant := by
  intro W hW hmajor hresult
  let T := K * (N + 2 : ℝ) ^ u
  let rr := transverseWorkingRadius (2 * 8 ^ 6 * V₀) (κ / 4) (2 * (G * Q + X))
  let Y := transverseWeightCost (2 * 8 ^ 6 * V₀) (κ / 4) (2 * (G * Q + X)) T
  let amp := δ ^ 2 / 2 * (α ^ 2 * P.r ^ 4)
  have hamp : 0 ≤ amp := by dsimp [amp]; positivity
  let ρ := P.r / (a * j)
  let τ := C * ρ / (Real.sqrt (α ^ 2) * j ^ 2)
  obtain ⟨_, _, _, _, hχ, _, hB, _, hK, _, _, _⟩ := hW
  rcases hresult with htail | ⟨i, hc, d₀, hd₀, hnear⟩
  · left
    rwa [real_well_physical_amplitude ha] at htail
  · right
    let f := realChartValue (S.signedProfile P.threshold_pos hj (α ^ 2) b)
    let m := measuredTransverseMinimum (movingRealAxis f (e i) κ w x) (movingRealRows f x) rr
    let g := Y * τ ^ 3 / max τ |m|
    rw [real_well_physical_amplitude ha] at hc
    obtain ⟨g₀, m₀, hg₀, hgcap, hm₀, hfactors⟩ := hc
    have hgphys : g₀ ≤ amp * g := hgcap
    refine ⟨g₀, hg₀, ⟨m₀, hm₀, hfactors⟩, (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hgphys (sq_nonneg _))).trans (hmajor _ ?_)⟩
    · have hsmall := hε₀.eventually (gt_mem_nhds (lt_min hd₀ zero_lt_one))
      filter_upwards [hsmall] with n hn
      refine ⟨x, fun y hy ↦ ?_⟩
      have hyx : ‖y - x‖ ≤ ε n := by simpa [dist_eq_norm] using hy
      have hyX : ‖y‖ ≤ X := by
        have hdist : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by simpa using norm_add_le (y - x) x
        linarith only [hdist, hyx, lt_of_lt_of_le hn (min_le_right ..), hx]
      refine ⟨mem_closedBall_zero_iff.mpr hyX, ?_⟩
      have hz := hnear (le_trans hn.le (min_le_left ..)) y hy
      let F₅ := (T + 28 ^ 6 * V₀ * X) * C ^ 2
      let χ := F₅ + 1 + (T + 1) * C ^ 2 + (24 / t) ^ 5 * M * G ^ 5 * X + 2 * G
      let z := signedMixedOutput h (by omega) 1
        (y, S.signedWellObservation (by omega) hj (α ^ 2) b 1 0 y)
      have hdya := mixedRealWellHeight_sampled_dyadic (by omega : 4 ≤ 2 * d) two
        (rationalDenominator d p U) b (1 + 8 * C₀) B₀ ((1 / 2 : ℝ) / 2) (max D V₀ + 1)
        X rr (T₀ * ε n) (γ / 8) P.threshold_pos hl ⟨hla, hal⟩ (sq_pos_of_pos hα) hj hC
        (show 0 ≤ C₁ * χ from hχ.le) hB hK
        (retainedFlagWindow h (by omega) P.r l (4 * C₀) K₁) z
      have hw := (show ENNReal.ofReal g ≤ _ from hz).trans hdya
      dsimp only [RealWellMeasuredWindow.height, RealWellMeasuredWindow.denominatorHeight,
        RealWellMeasuredWindow.denominatorHeightAtScale]
      rw [hobs y hyX, one_pow, mul_one, ← mul_assoc, ENNReal.ofReal_mul
        (show 0 ≤ j⁻¹ ^ 2 * amp from mul_nonneg (sq_nonneg _) hamp)]
      simpa only [W, sampledRealWellWindow, Real.sqrt_sq hα.le, χ, F₅, z, T, rr, amp] using
        mul_le_mul_of_nonneg_left hw
        (bot_le : 0 ≤ ENNReal.ofReal (j⁻¹ ^ 2 * amp))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
