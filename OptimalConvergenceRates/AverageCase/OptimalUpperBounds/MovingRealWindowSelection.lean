import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.MovingRealWindowSample
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledRealWellDepth

/-! The selected mixed or projected center supplies both directions for the real depth
alternative. In the single-well case both entries refer to the same angular well. -/

noncomputable section

open Set Metric
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private abbrev Plane := Fin 2 → ℝ

/-- At one well the second center equation is a projection. At two wells both
center equations are transverse cubic equations. -/
def realWindowProjection (two : Bool) (i : Fin 2) := !two && (i == 1)

/-- The selected point, its signed angular charts, and the control of the two equations
on nearby points. All radii and derivative bounds are uniform over sampled forms. -/
structure MovingRealVertex (f : Plane → ℝ) (two : Bool) (e : Fin 2 → Plane)
    (c w X D T : ℝ) where
  point : Plane
  inside : ‖point‖ + 1 ≤ X
  unit : ∀ i, e i 0 ^ 2 + e i 1 ^ 2 = 1
  same : two = false → e 1 = e 0
  analytic : ∀ y ∈ closedBall 0 X, AnalyticAt ℝ f y
  third : ∀ y ∈ closedBall 0 X, ‖iteratedFDeriv ℝ 3 f y‖ ≤ D
  charts : ∀ i, ∀ y ∈ closedBall 0 X, AngularChart c w (vertexJets f (e i) (vertexNormal (e i)) 4 y)
  mixed : ∀ i, wellMixed f (e i) c w point = 0
  slopes : ∀ i, let q := vertexJets f (e i) (vertexNormal (e i)) 4 point
                let s := wellAngle f (e i) c w point
                s ∈ Icc (-w) w ∧ angularQuarticSlope q s = 0 ∧ c ≤ angularQuarticCurvature q s
  near : ∀ {d : ℝ}, d ≤ 1 → ∀ y ∈ closedBall point d, y ∈ closedBall 0 X ∧
    ∀ i, |wellMixed f (e i) c w y| ≤ T * d ∧
      (if two then |wellMixed f (e (Fin.rev i)) c w y| else |wellProjection f (e i) c w y|) ≤ T * d

def MovingRealVertex.direction {f : Plane → ℝ} {two : Bool} {e : Fin 2 → Plane} {c w X D T : ℝ}
    (V : MovingRealVertex f two e c w X D T) (hw : w ≤ 1) (i : Fin 2) :
    VertexWellDirection f V.point c where
  e := e i
  s := wellAngle f (e i) c w V.point
  unit := V.unit i
  slope_bound := abs_le.mpr ⟨(neg_le_neg hw).trans (V.slopes i).1.1, (V.slopes i).1.2.trans hw⟩
  mixed_cubic := V.mixed i
  stationary := (V.slopes i).2.1
  curvature := (V.slopes i).2.2

/-- Package the two center equations and their bounds on nearby centers. -/
def MovingRealVertex.of_center {f : Plane → ℝ} {e : Fin 2 → Plane} {two : Bool}
    {c w X D T : ℝ} {x : Plane} (hx : ‖x‖+1 ≤ X) (hunit : ∀ i, e i 0^2+e i 1^2 = 1)
    (hsame : two = false → e 1 = e 0) (hf : ∀ y ∈ closedBall 0 X, AnalyticAt ℝ f y)
    (hD₃ : ∀ y ∈ closedBall 0 X, ‖iteratedFDeriv ℝ 3 f y‖ ≤ D)
    (hch : ∀ i, ∀ y ∈ closedBall 0 X, AngularChart c w (vertexJets f (e i) (vertexNormal (e i)) 4 y))
    (hz : ∀ i, wellCenterField (realWindowProjection two i) f (e i) c w x = 0)
    (hmin : ∀ i, let q := vertexJets f (e i) (vertexNormal (e i)) 4 x
      let s := wellAngle f (e i) c w x
      s ∈ Icc (-w) w ∧ angularQuarticSlope q s = 0 ∧ c ≤ angularQuarticCurvature q s)
    (hnear : ∀ {d : ℝ}, d ≤ 1 → ∀ y ∈ closedBall x d, y ∈ closedBall 0 X ∧
      ∀ i, |wellCenterField (realWindowProjection two i) f (e i) c w y| ≤ T*d) :
    MovingRealVertex f two e c w X D T := by
  refine ⟨x, hx, hunit, hsame, hf, hD₃, hch, ?_, hmin, ?_⟩
  · intro i
    cases two
    · have he : e i = e 0 := by fin_cases i <;> first | rfl | exact hsame rfl
      rw [he]
      exact hz 0
    · exact hz i
  · intro d₀ hd₀ y hy
    obtain ⟨hy', hyrows⟩ := hnear hd₀ y hy
    refine ⟨hy', fun i ↦ ?_⟩
    cases two
    · have he : e i = e 0 := by fin_cases i <;> first | rfl | exact hsame rfl
      rw [he]
      exact ⟨hyrows 0, (hsame rfl) ▸ hyrows 1⟩
    · exact ⟨hyrows i, hyrows (Fin.rev i)⟩

theorem sampled_moving_real_vertex {M t Q G Z W κ c₀ : ℝ} (hM : 0 ≤ M) (ht : 0 < t)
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
      ∀ (two : Bool) (e : Fin 2 → Plane), (two = false → e 1 = e 0) →
      (∀ i, NondegenerateWell f (e i) c₀) →
      κ ≤ |vertexDet (wellLinearRow (realWindowProjection two 0) f (e 0))
        (wellLinearRow (realWindowProjection two 1) f (e 1))| →
        Nonempty (MovingRealVertex f two e c₀ w P₀ D T) ∨
        ∃ k ≤ 3, LocalSquareFactors P.f (pathRadiusFraction c (3+h)*r) 0
          (max (2*B) ((2/(δ^2*a^4))⁻¹*max (M*B₀) (2*H^2))) (k+2*(1+h)^2+((3+h)-2)) := by
  obtain ⟨B₀, C, X, w, ε, T, D, hB₀, hC, hX, hw, hw₁, hε, hT, hD, hs⟩ :=
    sampled_well_vertex_with_charts hM ht hQ hG hZ hW hκ hc₀
  refine ⟨B₀, C, X, w, ε, T, D, hB₀, hC, hX, hw, hw₁, hε, hT, hD, ?_⟩
  intro h d a δ c B R H J V ha hδ p U F P S r j A hr hj hA b hPr hG' hA' hsmall
    q hq hfour f two e hsame hwell hdet
  apply (hs S hr hj hA b hPr hG' hA' hsmall q hq hfour (realWindowProjection two) e hwell hdet).imp_left
  rintro ⟨hf, hD₃, hch, x, hx, hz, hmin, hnear, _⟩
  exact ⟨MovingRealVertex.of_center hx (fun i ↦ (hwell i).1) hsame hf hD₃ hch hz
    (fun i ↦ ⟨(hmin i).1,(hmin i).2.1,(hmin i).2.2.1⟩) hnear⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
