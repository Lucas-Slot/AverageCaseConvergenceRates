import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FrozenSignedSlopes

/-! Area of a gradient window for the true sampled micro-profile when the
nonlinear coordinates are fixed. Each slope may use its own parent scale,
stationary graph and stopping witness. -/

noncomputable section
open Set Metric MeasureTheory Matrix
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def SignedSlopeSection {h d : ℕ} (hd : 1 ≤ 2*d) (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h))
    (l : ℝ) {δ r j : ℝ} (hδ : 0 < δ) (hr : 0 < r) (hj : 0 < j) (c B R t H J M Q V A e L : ℝ)
    (x y : Fin 2 → ℝ) (W : Set (Fin 2 → ℝ))
    (z : TiltPlane × (slopeComplement hd (softFlagEmbedding h) → ℝ)) : Prop :=
  ∃ (F : Form ((3+h)+1) (2*d)) (P : StoppingInput (3+h)) (a : ℝ) (ha : 0 < a)
    (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V),
    splitTiltJet (slopeIndexEquiv hd (softFlagEmbedding h)) (projectiveTaylorBlock le_rfl p U F) = z ∧
    P.r = r ∧ l ≤ a ∧ a ≤ 2*l ∧
    slopeCoefficients (microProfile (realChartValue (S.signedProfile hr hj A e)) x L) y ∈ W

theorem signed_slope_fiber_volume (h : ℕ) {J R t H : ℝ} (hJ : 0 ≤ J) (hR : 0 < R)
    (ht : 0 < t) (hH : 0 < H) :
    ∃ η : ℝ, 0 < η ∧ ∀ {d : ℕ} (hd : 1 ≤ 2*d) (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h))
      {l δ r j A L P₀ : ℝ} (hl : 0 < l) (hδ : 0 < δ) (hr : 0 < r) (hj : 0 < j)
      (hA : 0 < A) (hL : 0 < L) (c B M Q V e : ℝ) (x y : Fin 2 → ℝ), 0 ≤ P₀ →
      ‖x+L • y‖ ≤ P₀ → r/l ≤ η → r/(l*j)*(1+j+|e|)*(P₀+5) ≤ η →
      ∀ (z : slopeComplement hd (softFlagEmbedding h) → ℝ) (E : Set TiltPlane) (W : Set (Fin 2 → ℝ)),
      (∀ v ∈ E, SignedSlopeSection hd p U l hδ hr hj c B R t H J M Q V A e L x y W (v,z)) →
      volume E ≤ ENNReal.ofReal (δ^2*A^2*r^6*j*L^6/4) * volume W := by
  obtain ⟨η,hη,Hf⟩ := frozen_signed_slope_profile h hJ hR ht hH
  refine ⟨η,hη,?_⟩
  intro d hd p U l δ r j A L P₀ hl hδ hr hj hA hL c B M Q V e x y hP hx hσ hscale z E W hstop
  by_cases hn : E.Nonempty
  · obtain ⟨v₀,hv₀⟩ := hn
    obtain ⟨F,P,a,ha,S,hF,hPr,hla,hal,_⟩ := hstop v₀ hv₀
    let T := signedSlopeMatrix δ A r j L e
    let f := realChartValue (S.signedProfile hr hj A e)
    let q := slopeCoefficients (microProfile f x L) y - T.mulVec (WithLp.ofLp v₀)
    rw [← signed_slope_window_volume hδ hA hr hj hL e q W]
    apply measure_mono
    intro v hv
    obtain ⟨G,P',b,hb,S',hG,hPr',hlb,hbl,hW⟩ := hstop v hv
    let g := realChartValue (S'.signedProfile hr hj A e)
    have hsmall {a : ℝ} (ha : l ≤ a) : r/a ≤ η :=
      (div_le_div_of_nonneg_left hr.le hl ha).trans hσ
    have H := Hf hd p U F G hl ha hb hδ S S' hla hal hlb hbl (hPr ▸ hsmall hla)
      (hPr' ▸ hsmall hlb) ((congrArg Prod.snd hG).trans (congrArg Prod.snd hF).symm)
      hr hj hA e hP hscale
    have hmem : x+L • y ∈ ball 0 (P₀+5) := mem_ball_zero_iff.mpr (by linarith)
    obtain ⟨hf,he⟩ := H
    have hh := micro_slope_difference x y hL δ A r j e _ (hf _ hmem).differentiableAt
      (he.eventuallyEq_of_mem (isOpen_ball.mem_nhds hmem))
    change slopeCoefficients (microProfile g x L) y ∈ W at hW
    change slopeCoefficients (microProfile g x L) y =
      slopeCoefficients (microProfile f x L) y + T.mulVec _ at hh
    simp only [hG,hF] at hh
    change slopeCoefficients (microProfile g x L) y = slopeCoefficients (microProfile f x L) y +
      T.mulVec (WithLp.ofLp v-WithLp.ofLp v₀) at hh
    rw [T.mulVec_sub] at hh
    change q+T.mulVec (WithLp.ofLp v) ∈ W
    convert hW using 1
    rw [hh]
    dsimp only [q]
    abel
  · simp [not_nonempty_iff_eq_empty.mp hn]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
