import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealWellVertex
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedWellDerivatives

/-! Selection and thickening of the real vertex in the actual signed profile.
A failed exact stop supplies all analytic estimates needed for the selection. -/

noncomputable section
open Set Metric
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem sampled_well_vertex_with_charts {M t Q G Z W κ c₀ : ℝ} (hM : 0 ≤ M) (ht : 0 < t)
    (hQ : 0 ≤ Q) (hG : 1 ≤ G) (hZ : 0 < Z) (hW : 0 ≤ W) (hκ : 0 < κ) (hc₀ : 0 < c₀) :
    ∃ B₀ C P₀ w ε T D : ℝ, 0 < B₀ ∧ 0 < C ∧ 0 < P₀ ∧ 0 < w ∧ w ≤ 1 ∧ 0 < ε ∧ 0 < T ∧ 0 < D ∧
    ∀ {h d : ℕ} {a δ c B R H J V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
      {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
      (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
      {r j A : ℝ} (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (b : ℝ), P.r = r →
      1+j+|b| ≤ G → Real.sqrt A*j^2 ≤ Z → C*(r/a)/(Real.sqrt A*j^3) ≤ ε →
      ∀ q : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ, HasFPowerSeriesAt (S.signedProfile hr hj A b) q 0 →
      (∀ v : Fin 2 → ℝ, ‖v‖ ≤ 1 → |directionalCoeff q (realSlice v) 4| ≤ W) →
      let f := realChartValue (S.signedProfile hr hj A b)
      ∀ (proj : Fin 2 → Bool) (e : Fin 2 → Fin 2 → ℝ), (∀ i, NondegenerateWell f (e i) c₀) →
      κ ≤ |vertexDet (wellLinearRow (proj 0) f (e 0)) (wellLinearRow (proj 1) f (e 1))| →
        ((∀ y ∈ closedBall 0 P₀, AnalyticAt ℝ f y) ∧
          (∀ y ∈ closedBall 0 P₀, ‖iteratedFDeriv ℝ 3 f y‖ ≤ D) ∧
          (∀ i, ∀ y ∈ closedBall 0 P₀, AngularChart c₀ w (vertexJets f (e i) (vertexNormal (e i)) 4 y)) ∧
          ∃ x : Fin 2 → ℝ, ‖x‖+1 ≤ P₀ ∧
          (∀ i, wellCenterField (proj i) f (e i) c₀ w x = 0) ∧
          (∀ i, let qₓ := vertexJets f (e i) (vertexNormal (e i)) 4 x
                let s := wellAngle f (e i) c₀ w x
                s ∈ Icc (-w) w ∧ angularQuarticSlope qₓ s = 0 ∧ c₀ ≤ angularQuarticCurvature qₓ s ∧
                  IsMinOn (angularQuarticValue qₓ) (Icc (-w) w) s) ∧
          (∀ {d₀ : ℝ}, d₀ ≤ 1 → ∀ y ∈ closedBall x d₀,
            y ∈ closedBall 0 P₀ ∧ ∀ i, |wellCenterField (proj i) f (e i) c₀ w y| ≤ T*d₀) ∧
          ∀ y ∈ closedBall 0 P₀, (∀ i, wellCenterField (proj i) f (e i) c₀ w y = 0) → y = x) ∨
        ∃ k ≤ 3, LocalSquareFactors P.f (pathRadiusFraction c (3+h)*r) 0
          (max (2*B) ((2/(δ^2*a^4))⁻¹*max (M*B₀) (2*H^2))) (k+2*(1+h)^2+((3+h)-2)) := by
  obtain ⟨B₀, C, B₁, hB₀, hC, hB₁, hder⟩ := signed_well_derivatives hM ht hQ hG hZ hW
  let V₀ := (2 * max 1 (2*B₁) / κ) * B₁
  have hV₀ : 0 ≤ V₀ := by dsimp [V₀]; positivity
  let P₀ := 2*V₀+2
  have hP₀ : 0 < P₀ := by dsimp [P₀]; positivity
  obtain ⟨M₁, K, ε₁, hM₁, hK, hε₁, hdisk⟩ := hder hP₀.le
  have hsize : V₀ ≤ P₀/2 := by dsimp only [P₀]; linarith
  obtain ⟨w, η, T, hw, hw₁, hη, hT, hver⟩ := real_well_vertex_with_charts hP₀.le hB₁.le hM₁.le hκ hc₀ hsize
  let ε := min ε₁ (η/K)
  refine ⟨B₀, C, P₀, w, ε, T, M₁, hB₀, hC, hP₀, hw, hw₁, lt_min hε₁ (div_pos hη hK), hT, hM₁, ?_⟩
  intro h d a δ c B R H J V ha hδ p U F P S r j A hr hj hA b hPr he hZ' hsmall q hq hfour f proj e hwells hdet
  rcases hdisk S hr hj hA b hPr he hZ' (hsmall.trans (min_le_left ..)) q hq hfour with Hder | Hcert
  · left
    obtain ⟨h₃, h₄, ha', hlow, h₅⟩ := Hder
    have Hratio := (le_div_iff₀ hK).mp (hsmall.trans (min_le_right .. : ε ≤ η/K))
    obtain ⟨hchart, x, _, hnorm, hzero, hmin, hthick, huniq⟩ :=
      hver f proj e hwells hdet ha' h₃ h₄ (hlow 3 (by decide)) (hlow 4 (by decide)) (fun y hy ↦ (h₅ y hy).trans (by linarith only [Hratio]))
    have hinside : ‖x‖+1 ≤ P₀ := by
      change ‖x‖ ≤ 2*V₀ at hnorm
      dsimp only [P₀]; linarith
    refine ⟨ha', hlow 3 (by decide), hchart, x, hinside, hzero, hmin, ?_, huniq⟩
    intro d₀ hd₀ y hy
    have hy' : y ∈ closedBall 0 P₀ := closedBall_subset_closedBall'
      (by rw [dist_zero_right]; linarith only [hinside, hd₀]) hy
    refine ⟨hy', fun i ↦ (hthick y hy' i).trans (mul_le_mul_of_nonneg_left ?_ hT.le)⟩
    exact (dist_eq_norm y x) ▸ mem_closedBall.mp hy
  · exact Or.inr Hcert

theorem sampled_well_vertex {M t Q G Z W κ c₀ : ℝ} (hM : 0 ≤ M) (ht : 0 < t)
    (hQ : 0 ≤ Q) (hG : 1 ≤ G) (hZ : 0 < Z) (hW : 0 ≤ W) (hκ : 0 < κ) (hc₀ : 0 < c₀) :
    ∃ B₀ C P₀ w ε T : ℝ, 0 < B₀ ∧ 0 < C ∧ 0 < P₀ ∧ 0 < w ∧ w ≤ 1 ∧ 0 < ε ∧ 0 < T ∧
    ∀ {h d : ℕ} {a δ c B R H J V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
      {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
      (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
      {r j A : ℝ} (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (b : ℝ), P.r = r →
      1+j+|b| ≤ G → Real.sqrt A*j^2 ≤ Z → C*(r/a)/(Real.sqrt A*j^3) ≤ ε →
      ∀ q : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ, HasFPowerSeriesAt (S.signedProfile hr hj A b) q 0 →
      (∀ v : Fin 2 → ℝ, ‖v‖ ≤ 1 → |directionalCoeff q (realSlice v) 4| ≤ W) →
      let f := realChartValue (S.signedProfile hr hj A b)
      ∀ (proj : Fin 2 → Bool) (e : Fin 2 → Fin 2 → ℝ), (∀ i, NondegenerateWell f (e i) c₀) →
      κ ≤ |vertexDet (wellLinearRow (proj 0) f (e 0)) (wellLinearRow (proj 1) f (e 1))| →
        (∃ x : Fin 2 → ℝ, ‖x‖+1 ≤ P₀ ∧
          (∀ i, wellCenterField (proj i) f (e i) c₀ w x = 0) ∧
          (∀ i, let qₓ := vertexJets f (e i) (vertexNormal (e i)) 4 x
                let s := wellAngle f (e i) c₀ w x
                s ∈ Icc (-w) w ∧ angularQuarticSlope qₓ s = 0 ∧ c₀ ≤ angularQuarticCurvature qₓ s ∧
                  IsMinOn (angularQuarticValue qₓ) (Icc (-w) w) s) ∧
          (∀ {d₀ : ℝ}, d₀ ≤ 1 → ∀ y ∈ closedBall x d₀,
            y ∈ closedBall 0 P₀ ∧ ∀ i, |wellCenterField (proj i) f (e i) c₀ w y| ≤ T*d₀) ∧
          ∀ y ∈ closedBall 0 P₀, (∀ i, wellCenterField (proj i) f (e i) c₀ w y = 0) → y = x) ∨
        ∃ k ≤ 3, LocalSquareFactors P.f (pathRadiusFraction c (3+h)*r) 0
          (max (2*B) ((2/(δ^2*a^4))⁻¹*max (M*B₀) (2*H^2))) (k+2*(1+h)^2+((3+h)-2)) := by
  obtain ⟨B₀, C, P₀, w, ε, T, D, hB₀, hC, hP₀, hw, hw₁, hε, hT, _, hs⟩ :=
    sampled_well_vertex_with_charts hM ht hQ hG hZ hW hκ hc₀
  refine ⟨B₀, C, P₀, w, ε, T, hB₀, hC, hP₀, hw, hw₁, hε, hT, ?_⟩
  intro h d a δ c B R H J V ha hδ p U F P S r j A hr hj hA b hPr he hZ' hsmall
    q hq hfour f proj e hwells hdet
  exact (hs S hr hj hA b hPr he hZ' hsmall q hq hfour proj e hwells hdet).imp_left
    (fun z ↦ z.2.2.2)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
