import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealQuarticRootClassification
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledJointRealWindowMean

/-! The neighborhood of a real-root limiting quartic and the Gaussian shell
estimate share the same two depth tolerances. -/

noncomputable section

open Set Metric MeasureTheory Filter
open scoped ENNReal Topology
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private abbrev Plane := Fin 2 → ℝ

set_option maxHeartbeats 1400000 in
/-- Each real-root quartic limit has a fixed coefficient ball and a single
choice of branch on which the shell majorant controls every sampled profile. -/
theorem sampled_real_root_joint_mean (h d : ℕ) (hd : 2 ≤ d)
    {q₀ : Fin 5 → ℝ} {e₀ : Plane} (he : e₀ 0 ^ 2 + e₀ 1 ^ 2 = 1)
    (hz : binaryQuarticValue q₀ (e₀ 0) (e₀ 1) = 0)
    (hn : ∀ x y, 0 ≤ binaryQuarticValue q₀ x y) (hfour : ¬ IsFourthPowerQuartic q₀)
    {R t H J M V G Z C₀ c δ Q A₀ W₄ : ℝ} (hR : 0 < R) (ht : 0 < t)
    (hH : 0 < H) (hJ : 0 ≤ J) (hM : 0 ≤ M) (hV : 0 ≤ V) (hG : 1 ≤ G) (hZ : 0 ≤ Z)
    (hC₀ : 0 ≤ C₀) (hδ : 0 < δ) (hQ : 0 ≤ Q) (hA₀ : 0 < A₀) (hW₄ : 0 ≤ W₄) :
    ∃ (two : Bool) (κ η γ Rq Bcap X T₀ D V₀ C ε₀ K B₀ C₁ K₁ ηobs Dobs : ℝ) (u : ℕ),
      0 < κ ∧ 0 < η ∧ η ≤ 1 ∧ 0 < γ ∧ 0 < Rq ∧
      0 < Bcap ∧ 0 < X ∧ 0 < T₀ ∧ 0 < D ∧ 0 < V₀ ∧ 0 < C ∧
      0 < ε₀ ∧ 0 < K ∧ 0 < B₀ ∧ 0 < C₁ ∧ 0 < K₁ ∧
      0 < ηobs ∧ 0 < Dobs ∧
    ∀ {r l j α θ : ℝ}, (hr : 0 < r) → r ≤ 1 / 2 → 0 < l → 2 * l ≤ 1 →
      (hj : 0 < j) → 0 < α → 0 < θ → θ ≤ 1 → ∀ b : ℝ, 1 + j + |b| ≤ G →
      α * j ^ 2 ≤ A₀ → r / l ≤ ηobs → r / (l * j) * (1 + j + |b|) * (X + 5) ≤ ηobs →
      ∀ {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ) [SFinite ν] {T : Set Θ},
      MeasurableSet T → ∀ A : Θ → AffineParameters (3 + h), Measurable A →
      (∀ i ∈ T, ∃ U : ChartFrame (3 + h), A i = (frameParameters (A i).1 U).1 ∧
        ‖frameParameters (A i).1 U‖ ≤ Z) → ∀ (N : ℕ),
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
        ‖(movingRealRows f 0).2.2 - q₀‖ < Rq →
        (∃ k ≤ 3, LocalSquareFactors P.f (pathRadiusFraction c (3 + h) * P.r) 0
          (max (2 * B) ((2 / (δ ^ 2 * a ^ 4))⁻¹ * max (M * Bcap) (2 * H ^ 2)))
          (k + 2 * (1+h)^2 + ((3+h)-2))) ∨
          S.selectedRealWellCertificate j (α ^ 2) κ G X V₀ K u N (majorant (F, i)) := by
  have H : ∃ two : Bool, RealQuarticRootNeighborhood q₀ two := by
    rcases real_quartic_double_root_neighborhood he hz hn hfour with H | H
    · exact ⟨false, H⟩
    · exact ⟨true, H⟩
  obtain ⟨two, hroot⟩ := H
  obtain ⟨κ, η, γ, hκ, hη, hη₁, hγ, hball⟩ := hroot.ball
  obtain ⟨Bcap, X, T₀, D, V₀, C, ε₀, ε₁, ε₂, K, B₀, C₁, K₁, ηobs, Dobs, u, hcap,
    hX, hT₀, hD, hV₀, hC, hε₀, hε₁, hε₂, hK, hB₀, hC₁, hK₁, hηobs, hDobs, hmean⟩ :=
    sampled_real_well_joint_mean h d hd (c := c) hR ht hH hJ hM hV hG hZ hC₀ hδ hQ
      hA₀ hW₄ hκ hγ hη hη₁
  obtain ⟨Rq, hRq, hnear⟩ := hball ε₁ ε₂ hε₁ hε₂
  refine ⟨two, κ, η, γ, Rq, Bcap, X, T₀, D, V₀, C, ε₀, K, B₀, C₁, K₁, ηobs, Dobs, u,
    hκ, hη, hη₁, hγ, hRq, hcap, hX, hT₀, hD, hV₀, hC, hε₀, hK, hB₀, hC₁, hK₁, hηobs, hDobs, ?_⟩
  intro r l j α θ hr hr₁ hl hl₁ hj hα hθ hθ₁ b hb hA₀' hσobs hscale
    Θ _ ν _ T hT A hA hframe N W hguard
  obtain ⟨g, hmg, hbudget, hall⟩ :=
    hmean hr hr₁ hl hl₁ hj hα hθ hθ₁ b hb hA₀' hσobs hscale ν hT A hA hframe two N hguard
  refine ⟨g, hmg, hbudget, ?_⟩
  intro i hi U p hAi hp F P a B ha S hPr hla hal hF σ hσ hσt hsep hbox ρ hρ₁ hρX hsmall
    v hv hfourBound f hlead hq
  have hzero : realSlice (0 : Plane) = 0 := by ext k; simp [realSlice]
  have hf : AnalyticAt ℝ f 0 := analytic_realChartValue (hzero.symm ▸ hv.analyticAt)
  obtain ⟨e, heq, hw, hreg⟩ := hnear f hf hq
  exact hall i hi U hAi hp S hPr hla hal hF hσ hσt hsep hbox hρ₁ hρX hsmall
    v hv hfourBound hlead e heq hw hreg

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
