import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledRealWindowCertificate
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.JointRealWindowMajorant

/-! Shell integration for actual one- and two-well sampled forms in the signed origin regime. -/

noncomputable section

open Set Metric MeasureTheory Filter
open scoped ENNReal Topology
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private abbrev Plane := Fin 2 → ℝ

/-- On genuine frame parameters the disk test gives the fixed-frame test at every center. -/
theorem RealWellMeasuredWindow.disk_frame {h d : ℕ} (W : RealWellMeasuredWindow)
    (hd : 4 ≤ 2 * d) (two : Bool) {A : AffineParameters (3 + h)} (p : Fin (3 + h) → ℝ)
    (U : ChartFrame (3 + h)) (ha : A = (frameParameters p U).1) (δ r l α j e : ℝ)
    (ε : ℕ → ℝ) (obs : (Fin 2 → ℝ) → SignedJointOutput h hd) (b : ℝ≥0∞) :
    SelectedRealWindowDisk (closedBall 0 W.centerBound) ε
      (fun n y ↦ W.affineHeight hd two A δ r l α j e (ε n) y (obs y)) b ↔
    SelectedRealWindowDisk (closedBall 0 W.centerBound) ε
      (fun n y ↦ W.height hd two p U δ r l α j e (ε n) y (obs y)) b := by
  subst A
  rfl

attribute [local irreducible] affineSignedObservation RealWellMeasuredWindow.affineMajorant
  RealWellMeasuredWindow.affineHeight RealWellMeasuredWindow.height SelectedRealWindowDisk
  sampledPhysicalObservationSet

set_option maxHeartbeats 2800000 in
-- The joint physical source and the deterministic branch have dependent chart parameters.
/-- For a measurable flag sampler, one joint majorant controls every real-well witness.
Its integral over the Kostlan law and sampler measure costs the sampler mass of the flag region
times the fixed shell budget. No regularity of the selected centers is needed. -/
theorem sampled_real_well_joint_mean (h d : ℕ) (hd : 2 ≤ d)
    {R t H J M V G Z C₀ c δ Q A₀ W₄ κ γ η : ℝ} (hR : 0 < R) (ht : 0 < t)
    (hH : 0 < H) (hJ : 0 ≤ J) (hM : 0 ≤ M) (hV : 0 ≤ V) (hG : 1 ≤ G) (hZ : 0 ≤ Z)
    (hC₀ : 0 ≤ C₀) (hδ : 0 < δ) (hQ : 0 ≤ Q) (hA₀ : 0 < A₀) (hW₄ : 0 ≤ W₄)
    (hκ : 0 < κ) (hγ : 0 < γ) (hη : 0 < η) (hη₁ : η ≤ 1) :
    ∃ (Bcap X T₀ D V₀ C ε₀ ε₁ ε₂ K B₀ C₁ K₁ ηobs Dobs : ℝ) (u : ℕ),
      0 < Bcap ∧ 0 < X ∧ 0 < T₀ ∧ 0 < D ∧ 0 < V₀ ∧ 0 < C ∧
      0 < ε₀ ∧ 0 < ε₁ ∧ 0 < ε₂ ∧ 0 < K ∧ 0 < B₀ ∧ 0 < C₁ ∧ 0 < K₁ ∧
      0 < ηobs ∧ 0 < Dobs ∧
    ∀ {r l j α θ : ℝ}, (hr : 0 < r) → r ≤ 1 / 2 → 0 < l → 2 * l ≤ 1 →
      (hj : 0 < j) → 0 < α → 0 < θ → θ ≤ 1 → ∀ b : ℝ, 1 + j + |b| ≤ G →
      α * j ^ 2 ≤ A₀ → r / l ≤ ηobs → r / (l * j) * (1 + j + |b|) * (X + 5) ≤ ηobs →
      ∀ {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ) [SFinite ν] {T : Set Θ},
      MeasurableSet T → ∀ A : Θ → AffineParameters (3 + h), Measurable A →
      (∀ i ∈ T, ∃ U : ChartFrame (3 + h), A i = (frameParameters (A i).1 U).1 ∧
        ‖frameParameters (A i).1 U‖ ≤ Z) → ∀ (two : Bool) (N : ℕ),
      let W := sampledRealWellWindow κ γ G C₀ X D T₀ V₀ C K B₀ C₁ K₁ Q t M u N
      W.guard r l α j θ →
      ∃ majorant : Form ((3 + h) + 1) (2 * d) × Θ → ℝ≥0∞, Measurable majorant ∧
        (∫⁻ v, majorant v ∂(law ((3 + h) + 1) (2 * d)).prod ν) ≤ ν T *
          W.budget (h := h) (by omega : 4 ≤ 2 * d) two Dobs δ r l α j θ ∧
      ∀ i ∈ T, ∀ U : ChartFrame (3 + h), let p := (A i).1
      A i = (frameParameters p U).1 → ‖frameParameters p U‖ ≤ Z →
      ∀ {F : Form ((3 + h) + 1) (2 * d)} {P : StoppingInput (3 + h)} {a B : ℝ}
        {ha : 0 < a} (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V),
        P.r = r → l ≤ a → a ≤ 2 * l → ‖F‖ ≤ Z →
        let σ := P.r / a
        σ ≤ 1 → σ ≤ t / 4 → J * σ ^ 2 ≤ min R (t / 8) / 4 →
        (∀ k : DerivativeSlot h, |projectiveTaylorBlock (by omega : 3 ≤ 2 * d) p U F
          (derivativeSlotEmbedding (by omega) k)| ≤ C₀ * jetWidth P.r a (slotKind k)) →
        let ρ := P.r / (a * j)
        ρ ≤ 1 → ρ * G * X ≤ t / 2 → ρ / (α * j ^ 2) ≤ ε₀ →
        ∀ v : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ,
        HasFPowerSeriesAt (S.signedProfile P.threshold_pos hj (α ^ 2) b) v 0 →
        (∀ z : Plane, ‖z‖ ≤ 1 → |directionalCoeff v (realSlice z) 4| ≤ W₄) →
        let f := realChartValue (S.signedProfile P.threshold_pos hj (α ^ 2) b)
        α ^ 2 ≤ |(movingRealRows (realChartValue S.b) 0).2.2 0| →
        ∀ e : Fin 2 → Plane, (two = false → e 1 = e 0) →
        (∀ i, NondegenerateWell f (e i) κ) →
        RealWellOriginRegime two ((movingRealRows f 0).2.2, e) η γ ε₁ ε₂ →
        (∃ k ≤ 3, LocalSquareFactors P.f (pathRadiusFraction c (3 + h) * P.r) 0
          (max (2 * B) ((2 / (δ ^ 2 * a ^ 4))⁻¹ * max (M * Bcap) (2 * H ^ 2)))
          (k + 2 * (1+h)^2 + ((3+h)-2))) ∨
          S.selectedRealWellCertificate j (α ^ 2) κ G X V₀ K u N (majorant (F, i)) := by
  obtain ⟨Bcap, X, w, T₀, D, V₀, C, ε₀, ε₁, ε₂, K, B₀, C₁, K₁, u,
    hcap, hX, _, _, hT₀, hD, hV₀, hC, hε₀, hε₁, hε₂, hK, hB₀, hC₁, hK₁, hbranch⟩ :=
    sampled_real_well_branch h d hd (c := c) hR ht hJ hM hV hG hZ hC₀ hδ hQ hA₀
      hW₄ hκ hγ hη hη₁
  obtain ⟨Kobs, s, R₀, k, ηobs, Dobs, _, _, _, _, hηobs, hDobs, hmean⟩ :=
    moving_physical_signed_height_mean h d (by omega) (c := c) hδ hR ht hH hJ hM hX.le Z V
  refine ⟨Bcap, X, T₀, D, V₀, C, ε₀, ε₁, ε₂, K, B₀, C₁, K₁, ηobs, Dobs, u, hcap,
    hX, hT₀, hD, hV₀, hC, hε₀, hε₁, hε₂, hK, hB₀, hC₁, hK₁, hηobs, hDobs, ?_⟩
  intro r l j α θ hr hr₁ hl hl₁ hj hα hθ hθ₁ b hb hA₀' hσobs hscale
    Θ _ ν _ T hT A hA hframe two N W hguard
  have hW : W.positive := sampledRealWellWindow_positive hγ (zero_lt_one.trans_le hG) hC₀
    hX.le hD.le hT₀.le hV₀.le hC hK.le hB₀.le hC₁ hK₁.le ht hM u N
  let E := sampledPhysicalObservationSet (d := d) T A δ r l
    (4 * max 1 (Real.sqrt ((3 / 4 : ℝ) * c))⁻¹) Kobs s M V
  let obs (v : (Form ((3 + h) + 1) (2 * d) × Θ) × Plane) :=
    affineSignedObservation (by omega : 4 ≤ 2 * d) (v.1.1, A v.1.2) r δ j (α ^ 2) b
      (δ * l * R₀) (δ ^ 2 * l ^ 4 * k ^ 2 / 2) 1 v.2
  have hmobs : Measurable obs := (measurable_affineSignedObservation (by omega : 4 ≤ 2 * d)
    r δ j (α ^ 2) b (δ * l * R₀) (δ ^ 2 * l ^ 4 * k ^ 2 / 2) 1).comp
      (((measurable_fst.comp measurable_fst).prodMk (hA.comp
        (measurable_snd.comp measurable_fst))).prodMk measurable_snd)
  obtain ⟨hE, hsource, hden⟩ := hmean hl hl₁ hr hr₁ hj (sq_pos_of_pos hα) zero_lt_one b
    hσobs hscale ν hT A hA hframe
  let ε (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hε (n) : 0 < ε n := by dsimp [ε]; positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let majorant := W.affineMajorant (by omega) two A δ r l α j b E obs ε
  obtain ⟨hm, hall, hbudget⟩ := W.affineMajorant_mean (by omega) two hA b hδ hr hl hα hj hθ hθ₁
    hDobs.le hW hguard (law _ _) ν T (E := E) hE hmobs ε hε (by
      intro y hy wf hwf
      simpa only [one_smul, zero_add] using hden 0 y
        (by simpa only [one_smul, zero_add, W, sampledRealWellWindow] using
          mem_closedBall_zero_iff.mp hy) wf hwf)
  refine ⟨majorant, hm, hbudget, ?_⟩
  intro i hi U p hAi hp F P a B ha S hPr hla hal hF σ hσ hσt hsep hbox ρ hρ₁ hρX hsmall
    v hv hfour f hlead e hsame horig hreg
  rcases hbranch S hF hp hl hla hal (hal.trans hl₁) hσ hσt hsep hbox hj (sq_pos_of_pos hα)
    b hb (by simpa only [Real.sqrt_sq hα.le] using hA₀') hρ₁ hρX
    (by simpa only [Real.sqrt_sq hα.le] using hsmall) v hv hfour hlead two e hsame horig hreg
    with hexact | ⟨x, hx, hdepth⟩
  · exact Or.inl hexact
  · obtain ⟨hFE, hobs⟩ := hsource i hi U hAi hp S hPr hla hal
    right
    apply S.selectedRealWellCertificate_of_depth hd hj hα b two x e u N hl hla hal hC hx
      ε hεlim (fun y ↦ obs ((F, i), y)) (fun y hy ↦ by
        simpa only [one_smul, zero_add] using
          hobs 0 y (by simpa only [one_smul, zero_add] using hy))
      (majorant (F, i)) hW _ (hdepth N)
    rw [hPr]
    intro z hz
    apply hall (F, i) hFE z
    exact (W.disk_frame (by omega) two p U hAi δ r l α j b ε
      (fun y ↦ obs ((F, i), y)) z).2 hz

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
