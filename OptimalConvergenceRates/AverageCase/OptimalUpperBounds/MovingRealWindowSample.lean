import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.MovingRealWindowThickening

/-! The measurable mixed height bounds the selected vertex weight at every observation
in a sufficiently small disk. All disk widths are proportional to its radius. -/

noncomputable section

open Set Metric MeasureTheory Filter
open scoped ENNReal Topology
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private abbrev Plane := Fin 2 → ℝ

/-- The order-five test at the physical origin is continuous as the chosen well rotates. -/
theorem continuous_physical_weak_fifth (f : Plane → ℝ) (j e : ℝ) :
    Continuous (fun u ↦ unitWellCoeff f 0 (signedFifthDirection j e u) 0 5) := by
  simp_rw [unitWellCoeff_pure]
  apply Continuous.div_const
  apply (iteratedFDeriv ℝ 5 f 0).cont.comp
  apply continuous_pi
  intro i
  apply continuous_pi
  intro k
  fin_cases k
  · exact (continuous_const.mul (continuous_apply 0)).add (continuous_const.mul (continuous_apply 1))
  · exact continuous_apply 1

/-- Both the leading-coefficient cutoff and the physical fifth bound persist on a disk.
Halving the cutoff and adding one to the fifth bound give strict margins at the vertex. -/
theorem movingRealWindow_physical_near {f physical : Plane → ℝ} {e x : Plane} {c w : ℝ}
    (hf : AnalyticAt ℝ f x) (he : e 0 ^ 2 + e 1 ^ 2 = 1) (hc : 0 < c)
    (hw : 0 < w) (hw₁ : w ≤ 1) (j b : ℝ) {η ρ W : ℝ} (hη : 0 < η) (hρ : 0 < ρ)
    (hchart : ∀ᶠ y in 𝓝 x, AngularChart c w (vertexJets f e (vertexNormal e) 4 y))
    (hq : η ≤ |(movingRealRows f x).2.2 0|)
    (h₅ : |unitWellCoeff physical 0 (signedFifthDirection j b (movingRealAxis f e c w x)) 0 5| ≤
      W * ρ) :
    ∀ᶠ y in 𝓝 x, η / 2 ≤ |(movingRealRows f y).2.2 0| ∧
      |unitWellCoeff physical 0 (signedFifthDirection j b (movingRealAxis f e c w y)) 0 5| ≤
        (W + 1) * ρ := by
  have hcq := ((continuous_apply (0 : Fin 5)).continuousAt.comp
    (movingRealRows_continuousAt hf).snd.snd).abs
  have hu := movingRealAxis_continuousAt hf he hc hw hw₁ hchart
  have hcu := ((continuous_physical_weak_fifth physical j b).continuousAt.comp hu).abs
  have hcut : η / 2 < η := by linarith
  have hfifth : W * ρ < (W + 1) * ρ := by nlinarith only [hρ]
  filter_upwards [hcq.eventually_const_lt (hcut.trans_le hq),
    hcu.eventually_lt_const (h₅.trans_lt hfifth)] with y hy hy'
  exact ⟨hy.le, hy'.le⟩


set_option maxHeartbeats 800000 in
/-- Domination throughout the area used for the moving-center integration.
The height numerator doubles and the weak fifth constant increases by one. -/
theorem sampled_real_window_shrinking_disk (h d : ℕ) (hd : 2 ≤ d) {R t J M V G Z C₀ c δ : ℝ}
    (hR : 0 < R) (ht : 0 < t) (hJ : 0 ≤ J) (hM : 0 ≤ M) (hV : 0 ≤ V) (hG₀ : 0 ≤ G)
    (hZ : 0 ≤ Z) (hC₀ : 0 ≤ C₀) (hδ : 0 < δ) :
    ∃ B₀ C₁ K₁ : ℝ, 0 < B₀ ∧ 0 < C₁ ∧ 0 < K₁ ∧
    ∀ {l a B H Q : ℝ} {ha : 0 < a} {p : Fin (3 + h) → ℝ} {U : ChartFrame (3 + h)}
      {F : Form ((3 + h) + 1) (2 * d)} {P : StoppingInput (3 + h)}
      (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V),
      ‖F‖ ≤ Z → ‖frameParameters p U‖ ≤ Z → 0 < l → l ≤ a → a ≤ 2 * l → a ≤ 1 →
      let σ := P.r / a
      σ ≤ 1 → σ ≤ t / 4 → J * σ ^ 2 ≤ min R (t / 8) / 4 →
      (∀ k : DerivativeSlot h, |projectiveTaylorBlock (by omega : 3 ≤ 2 * d) p U F
        (derivativeSlotEmbedding (by omega) k)| ≤ C₀ * jetWidth P.r a (slotKind k)) →
      ∀ {j A L : ℝ} (hj : 0 < j) (hA : 0 < A) (hL : 0 < L) (b : ℝ)
        (two : Bool) (x y₀ e v : Plane) (X D T W C η P₀ K Rv T₀ s κ w : ℝ),
      1 + j + |b| ≤ G → 0 ≤ T → 0 ≤ K → 0 < C → 0 < η → ‖x + L • y₀‖ < X →
      let ρ := P.r / (a * j)
      ρ ≤ 1 → ρ * G * X ≤ t / 2 →
      let τ := C * ρ / (Real.sqrt A * j ^ 2)
      let f := microProfile (realChartValue (S.signedProfile P.threshold_pos hj A b)) x L
      let q := movingRealRows f
      let u := movingRealAxis f e κ w
      let E := retainedFlagWindow h (by omega : 4 ≤ 2 * d) P.r l (4 * C₀) K₁
      let ε := C₁ * ((W + 1 + (T + 1) * C ^ 2 + (24 / t) ^ 5 * M * G ^ 5 * X + 2 * G) * ρ)
      0 < κ → 0 < w → w ≤ 1 → ‖y₀‖ < P₀ → e 0 ^ 2 + e 1 ^ 2 = 1 → v 0 ^ 2 + v 1 ^ 2 = 1 →
      (∀ y ∈ closedBall 0 P₀, AnalyticAt ℝ f y) →
      (∀ y ∈ closedBall 0 P₀, ‖iteratedFDeriv ℝ 3 f y‖ ≤ D) →
      (∀ y ∈ closedBall 0 P₀, AngularChart κ w (vertexJets f e (vertexNormal e) 4 y)) →
      (two = true → ∀ y ∈ closedBall 0 P₀, AngularChart κ w (vertexJets f v (vertexNormal v) 4 y)) →
      (∀ {d₀ : ℝ}, d₀ ≤ 1 → ∀ y ∈ closedBall y₀ d₀, y ∈ closedBall 0 P₀ ∧
        |wellMixed f e κ w y| ≤ T₀ * d₀ ∧
        (if two then |wellMixed f v κ w y| else |wellProjection f e κ w y|) ≤ T₀ * d₀) →
      (two = true → s < |vertexDet (u y₀) (movingRealAxis f v κ w y₀)|) →
      η ≤ |(q y₀).2.2 0| → ShallowOutputWindows (q y₀) (slopeCoefficients f y₀) (u y₀) D T τ →
      |unitWellCoeff (realChartValue S.b) 0 (signedFifthDirection j b (u y₀)) 0 5| ≤ W * ρ →
      ∃ r > 0, ∀ {d₀ : ℝ}, d₀ ≤ r → ∀ y ∈ closedBall y₀ d₀,
        ENNReal.ofReal (K * τ ^ 3 / max τ |measuredTransverseMinimum (u y₀) (q y₀) Rv|) ≤
          mixedRealWellHeight (by omega) two (rationalDenominator d p U) j b (1 + 8 * C₀) l B₀
            ε (η / 2) (D + 1) (T + 1) P₀ (2 * K) Rv τ (T₀ * d₀) s E
            (signedMixedOutput h (by omega) L (y, S.signedWellObservation (by omega) hj A b L x y)) := by
  obtain ⟨B₀, C₁, K₁, hB₀, hC₁, hK₁, hs⟩ :=
    sampled_real_window_height (c := c) h d hd hR ht hJ hM hV hG₀ hZ hC₀ hδ
  refine ⟨B₀, C₁, K₁, hB₀, hC₁, hK₁, ?_⟩
  intro l a B H Q ha p U F P S hF hp hl hla hal ha₁ σ hσ hσt hsep hbox j A L hj hA hL b
    two x y₀ e v X D T W C η P₀ K Rv T₀ s κ w hG hT hK hC hη hx ρ hρ₁ hρX τ f q u E ε
    hκ hw hw₁ hy₀ he hv hf hD hchart hchart' hsel hdet hq₀ hbase hfifth
  have hρ : 0 < ρ := div_pos P.threshold_pos (mul_pos ha hj)
  have hτ : 0 < τ := div_pos (mul_pos hC hρ) (mul_pos (Real.sqrt_pos.mpr hA) (sq_pos_of_pos hj))
  obtain ⟨r, hr, hwindow⟩ := movingRealWindow_shrinking_disk (R := Rv) two hκ hw hw₁ hτ
    hy₀ he hv hf hD hchart hchart' hsel hdet hbase
  have hdisk : ∀ᶠ y in 𝓝 y₀, y ∈ closedBall 0 P₀ :=
    closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr hy₀)
  have hphysical := movingRealWindow_physical_near ((hdisk.mono hf).self_of_nhds)
    he hκ hw hw₁ j b hη hρ (hdisk.mono hchart) hq₀ hfifth
  have hxy : ContinuousAt (fun y : Plane ↦ ‖x + L • y‖) y₀ := by fun_prop
  obtain ⟨r', hr', hball⟩ := Metric.mem_nhds_iff.mp
    (hphysical.and (hxy.eventually_lt_const hx))
  refine ⟨min r (r' / 2), lt_min hr (by positivity), ?_⟩
  intro d₀ hd₀ y hy
  obtain ⟨hwin, hver, hmin⟩ := hwindow (hd₀.trans (min_le_left ..)) y hy
  have hy' : y ∈ ball y₀ r' := mem_ball.mpr ((mem_closedBall.mp hy).trans_lt
    (hd₀.trans_lt ((min_le_right ..).trans_lt (by linarith))))
  obtain ⟨⟨hη', hfifth'⟩, hX⟩ := hball hy'
  have hann := hs S hF hp hl hla hal ha₁ hσ hσt hsep hbox hj hA hL b two x y (u y)
    X (D + 1) (T + 1) (W + 1) C (η / 2) P₀ (2 * K) Rv (T₀ * d₀) s hG
    (by linarith only [hT]) hX.le hρ₁ hρX hη' hwin hver hfifth'
  apply le_trans (ENNReal.ofReal_le_ofReal ?_) hann
  apply (div_le_div_iff₀ (hτ.trans_le (le_max_left ..)) (hτ.trans_le (le_max_left ..))).mpr
  change max τ |measuredTransverseMinimum (u y) (q y) Rv| ≤
    2 * max τ |measuredTransverseMinimum (u y₀) (q y₀) Rv| at hmin
  change K * τ ^ 3 * max τ |measuredTransverseMinimum (u y) (q y) Rv| ≤
    2 * K * τ ^ 3 * max τ |measuredTransverseMinimum (u y₀) (q y₀) Rv|
  calc
    _ ≤ K * τ ^ 3 * (2 * max τ |measuredTransverseMinimum (u y₀) (q y₀) Rv|) :=
      mul_le_mul_of_nonneg_left hmin (mul_nonneg hK (pow_nonneg hτ.le 3))
    _ = _ := by ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds


