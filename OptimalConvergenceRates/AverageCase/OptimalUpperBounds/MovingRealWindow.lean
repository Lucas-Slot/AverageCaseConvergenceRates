import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledRealWindowHeight
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledWellVertex

/-! # The real-well windows near a selected center

The distinguished transverse cubic and either a center projection or a second transverse cubic
have the same width as the center thickening. All rows use the quartic at the displaced point. -/

noncomputable section

open Set Metric Filter Matrix
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private abbrev Plane := Fin 2 → ℝ

/-- The measured Taylor rows at a point in the real chart. -/
def movingRealRows (f : Plane → ℝ) (y : Plane) :=
  binaryOutputEquiv (fun i ↦ binaryTaylorRow i f y)

/-- The direction in the quartic measured at the displaced vertex. -/
def movingRealAxis (f : Plane → ℝ) (e : Plane) (c w : ℝ) (y : Plane) :=
  wellAxis e (wellAngle f e c w y)

def movingRealSlice (f : Plane → ℝ) (y : Plane) : RealWellSlice :=
  let q := movingRealRows f y
  (y, q.2.1, q.1, slopeCoefficients f y)

private theorem secondary_rows {f : Plane → ℝ} {y u v : Plane} (hf : AnalyticAt ℝ f y)
    (hv : v 0 ^ 2 + v 1 ^ 2 = 1) :
    let a := (cubicHermiteMatrix (u 0) (u 1) (v 0) (v 1)).mulVec (movingRealRows f y).2.1
    |a 2| ≤ ‖iteratedFDeriv ℝ 3 f y‖ ∧ |a 3| ≤ ‖iteratedFDeriv ℝ 3 f y‖ := by
  intro a
  let c := vertexJets f v (vertexNormal v) 3 y
  have h (i : Fin 4) : |c i| ≤ ‖iteratedFDeriv ℝ 3 f y‖ :=
    (norm_le_pi_norm c i).trans (vertexRows_norm (vertexFrame_norm hv).1 (vertexFrame_norm hv).2 _)
  have he := vertex_output_cubic hf v (vertexNormal v) 1 0
  have h₂ : c 0 = a 2 := by
    rw [show a 2 = _ from (cubicHermiteMatrix_values _ _ _ _ _).2.2.1]
    simpa [binaryCubicValue, c, movingRealRows] using he
  have he' := wellAxis_mixed_cubic hf v 0 (u 0) (u 1)
  have h₃ : a 3 = c 1 := by
    change (cubicHermiteMatrix (v 0) (v 1) (u 0) (u 1)).mulVec (movingRealRows f y).2.1 1 = _
    simpa [wellAxis, movingRealRows, mixedCubicAtSlope, mixedCubicTilt, c] using he'
  exact ⟨h₂ ▸ h 0, h₃ ▸ h 1⟩

private theorem cubic_window_of_rows {u v : Plane} {q : Fin 4 → ℝ} {a d b t : ℝ}
    (h : let z := (cubicHermiteMatrix (u 0) (u 1) (v 0) (v 1)).mulVec q
         |z 0| ≤ a ∧ |z 1| ≤ d ∧ |z 2| ≤ b ∧ |z 3| ≤ t) :
    q ∈ realCubicWindow u v a d b t := by
  let z := (cubicHermiteMatrix (u 0) (u 1) (v 0) (v 1)).mulVec q
  have hz (i : Fin 4) : |z i| ≤ ![a,d,b,t] i := by
    fin_cases i
    exacts [h.1, h.2.1, h.2.2.1, h.2.2.2]
  exact ⟨fun i ↦ (abs_le.mp (hz i)).1, fun i ↦ (abs_le.mp (hz i)).2⟩

theorem movingRealWindow_one {f : Plane → ℝ} {e y : Plane} {c w D B P τ δ s : ℝ}
    (hf : AnalyticAt ℝ f y) (he : e 0 ^ 2 + e 1 ^ 2 = 1) (hy : ‖y‖ ≤ P)
    (hD : ‖iteratedFDeriv ℝ 3 f y‖ ≤ D) (hp : |wellProjection f e c w y| ≤ δ)
    (hm : |wellMixed f e c w y| ≤ δ) :
    let u := movingRealAxis f e c w y
    let q := movingRealRows f y
    |binaryCubicValue q.2.1 (u 0) (u 1)| ≤ B * τ ^ 2 →
      realVertexWindow false q.2.2 (movingRealSlice f y) u D B P τ δ s := by
  intro u q hc
  let v := vertexNormal u
  have hu := wellAxis_unit he (wellAngle f e c w y)
  have hv : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    change (-u 1) ^ 2 + (u 0) ^ 2 = 1
    change (u 0) ^ 2 + (u 1) ^ 2 = 1 at hu
    linarith only [hu, neg_sq (u 1)]
  obtain ⟨hproj, hmix⟩ := well_equation_strips hf e c w (v 0) (v 1)
  have hbound := secondary_rows (u := u) hf hv
  refine ⟨⟨hy, hproj.trans hp⟩, cubic_window_of_rows ⟨?_, hmix.trans hm,
    hbound.1.trans hD, hbound.2.trans hD⟩⟩
  exact ((cubicHermiteMatrix_values _ _ _ _ _).1 ▸ hc)

theorem movingRealWindow_two {f : Plane → ℝ} {e e' y : Plane} {c w D B P τ δ s : ℝ}
    (hf : AnalyticAt ℝ f y) (he' : e' 0 ^ 2 + e' 1 ^ 2 = 1) (hc : 0 < c) (hw : 0 < w)
    (hv : AngularChart c w (vertexJets f e' (vertexNormal e') 4 y))
    (hy : ‖y‖ ≤ P) (hD : ‖iteratedFDeriv ℝ 3 f y‖ ≤ D)
    (hm : |wellMixed f e c w y| ≤ δ) (hm' : |wellMixed f e' c w y| ≤ δ) :
    let u := movingRealAxis f e c w y
    let v := movingRealAxis f e' c w y
    let q := movingRealRows f y
    s ≤ |vertexDet u v| → quarticSlopePoly q.2.2 ≠ 0 →
    |binaryCubicValue q.2.1 (u 0) (u 1)| ≤ B * τ ^ 2 →
      realVertexWindow true q.2.2 (movingRealSlice f y) u D B P τ δ s := by
  intro u v q hdet hq hsh
  have hu' := wellAxis_unit he' (wellAngle f e' c w y)
  have hcrit : quarticAngularDerivative q.2.2 (v 0) (v 1) = 0 := by
    dsimp only [v, q, movingRealAxis, movingRealRows]
    rw [wellAxis_quartic_stationarity hf e' (wellAngle f e' c w y),
      show angularQuarticSlope _ (wellAngle f e' c w y) = 0 from
        (selectedAngularSlope_spec hw hc hv).2.1, mul_zero]
  have hmix := (well_equation_strips hf e c w (v 0) (v 1)).2.trans hm
  have hmix' := (well_equation_strips hf e' c w (u 0) (u 1)).2.trans hm'
  refine ⟨v, hu', mem_quarticCriticalAxes hq hu' hcrit, hdet, hy, cubic_window_of_rows
    ⟨?_, hmix, (secondary_rows (u := u) hf hu').1.trans hD, hmix'⟩⟩
  exact ((cubicHermiteMatrix_values _ _ _ _ _).1 ▸ hsh)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
