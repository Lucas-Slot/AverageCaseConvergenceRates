import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.MovingRealWindowRegime

/-! The common-center depth hypotheses use five continuous functions of the quartic
and its two unnormalized angular axes. -/

noncomputable section

open Set Metric
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private abbrev Plane := Fin 2 → ℝ
abbrev RealWellQuarticData := (Fin 5 → ℝ) × (Fin 2 → Plane)

private def quarticFrameRows (q : Fin 5 → ℝ) (u : Plane) :=
  (binaryFormChange 4 (vertexNormal u 0) (u 0) (vertexNormal u 1) (u 1)).mulVec q

/-- Weak depth, mixed curvature coefficient, discriminant of the complementary quadratic,
axis determinant, and sum of the two absolute depths. -/
def realWellQuarticTests (z : RealWellQuarticData) : Fin 5 → ℝ :=
  let depth (i : Fin 2) := |binaryQuarticValue z.1 (z.2 i 0) (z.2 i 1)|
  let r := quarticFrameRows z.1 (z.2 0)
  ![depth 0, r 2, 4 * r 2 * r 0 - (r 1) ^ 2, |vertexDet (z.2 0) (z.2 1)|, depth 0 + depth 1]

theorem realWellQuarticTests_continuous : Continuous realWellQuarticTests := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hc (i : Fin 2) : ContinuousAt (fun z : RealWellQuarticData ↦ z.2 i) x :=
    (continuous_apply i).continuousAt.comp continuousAt_snd
  have hdep (i : Fin 2) : ContinuousAt
      (fun z : RealWellQuarticData ↦ |binaryQuarticValue z.1 (z.2 i 0) (z.2 i 1)|) x := by
    unfold binaryQuarticValue
    fun_prop
  have hr := continuousAt_frame_row 4 (hc 0) (continuousAt_fst (p := x))
  have hr' (i : Fin 5) : ContinuousAt (fun z : RealWellQuarticData ↦ quarticFrameRows z.1 (z.2 0) i) x :=
    continuousAt_pi.mp hr i
  apply continuousAt_pi.mpr
  intro i
  fin_cases i
  · exact hdep 0
  · exact hr' 2
  · exact (((continuousAt_const.mul (hr' 2)).mul (hr' 0)).sub ((hr' 1).pow 2))
  · change ContinuousAt (fun z : RealWellQuarticData ↦ |vertexDet (z.2 0) (z.2 1)|) x
    unfold vertexDet
    fun_prop
  · exact (hdep 0).add (hdep 1)

/-- The signed quartic tests with fixed slack at the origin. -/
def RealWellOriginRegime (two : Bool) (z : RealWellQuarticData) (η γ ε₁ ε₂ : ℝ) : Prop :=
  let v := realWellQuarticTests z
  if two then 2 * γ ≤ v 3 ∧ v 4 ≤ ε₂ / 2
  else v 0 ≤ ε₁ / 2 ∧ 2 * η ≤ v 1 ∧ 8 * η ^ 2 ≤ v 2

def MovingRealVertex.quarticData {f : Plane → ℝ} {two : Bool} {e : Fin 2 → Plane} {c w X D T : ℝ}
    (V : MovingRealVertex f two e c w X D T) : RealWellQuarticData :=
  ((movingRealRows f V.point).2.2, fun i ↦ vertexWellAxis (e i) (wellAngle f (e i) c w V.point))

private theorem frameRows_at_well {f : Plane → ℝ} {x : Plane} (hf : AnalyticAt ℝ f x)
    (e : Plane) (s : ℝ) :
    quarticFrameRows (movingRealRows f x).2.2 (vertexWellAxis e s) =
      fun i ↦ vertexJets f (vertexWellAxis e s) (vertexWellNormal e s) 4 x i.rev := by
  have hn : vertexNormal (vertexWellAxis e s) = vertexWellNormal e s := by
    ext i
    fin_cases i <;> simp [vertexNormal, vertexWellAxis, vertexWellNormal, smul_eq_mul] <;> ring
  unfold quarticFrameRows movingRealRows
  rw [vertex_output_rows, hn]
  exact vertex_frame_binary_change hf _ _ _

theorem MovingRealVertex.quarticTests_regime {f : Plane → ℝ} {two : Bool} {e : Fin 2 → Plane}
    {c w X D T : ℝ} (V : MovingRealVertex f two e c w X D T) (hw₁ : w ≤ 1) (η γ ε₁ ε₂ : ℝ) :
    let v := realWellQuarticTests V.quarticData
    V.regime hw₁ η γ ε₁ ε₂ ↔
      if two then γ ≤ v 3 ∧ v 4 ≤ ε₂ else v 0 ≤ ε₁ ∧ η ≤ v 1 ∧ 4 * η ^ 2 ≤ v 2 := by
  intro v
  have hx : ‖V.point‖ ≤ X := by linarith only [V.inside]
  have hf := V.analytic _ (mem_closedBall_zero_iff.mpr hx)
  let d := V.direction hw₁
  have hd (i : Fin 2) : (d i).depth =
      binaryQuarticValue V.quarticData.1 (V.quarticData.2 i 0) (V.quarticData.2 i 1) := by
    have H := vertex_output_quartic hf (e i) (vertexNormal (e i)) 1 (wellAngle f (e i) c w V.point)
    simpa only [d, MovingRealVertex.direction, VertexWellDirection.depth,
      MovingRealVertex.quarticData, movingRealRows, one_mul, vertexWellAxis,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] using H
  have hr := frameRows_at_well hf (e 0) (wellAngle f (e 0) c w V.point)
  let row := quarticFrameRows V.quarticData.1 (V.quarticData.2 0)
  have hc₂ : (d 0).coeff 2 2 = row 2 := (congrFun hr 2).symm
  have hc₃ : (d 0).coeff 3 1 = row 1 := (congrFun hr 1).symm
  have hc₄ : (d 0).coeff 4 0 = row 0 := (congrFun hr 0).symm
  cases two
  · change (|(d 0).depth| ≤ ε₁ ∧ η ≤ (d 0).coeff 2 2 ∧
        4 * η ^ 2 ≤ 4 * (d 0).coeff 2 2 * (d 0).coeff 4 0 - ((d 0).coeff 3 1) ^ 2) ↔ _
    rw [hd, hc₂, hc₃, hc₄]
    rfl
  · change (γ ≤ |vertexDet (d 0).axis (d 1).axis| ∧ |(d 0).depth| + |(d 1).depth| ≤ ε₂) ↔ _
    rw [hd, hd]
    rfl

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
