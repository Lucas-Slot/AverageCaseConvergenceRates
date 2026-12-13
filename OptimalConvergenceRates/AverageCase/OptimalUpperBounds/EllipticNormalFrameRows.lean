import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticNormalCenterWindows
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticNormalAngularRows
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexFrameCoefficients

/-! The inverse shear of the measured quartic gives an actual Taylor series
in which the cubic is harmonic at the common center. -/

noncomputable section

open Set Metric Polynomial Matrix
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def ellipticNormalVertical (s d : ℝ) : Fin 2 → ℝ := ![-s/d,1/d]

private theorem normal_cubic_value (w : Fin 12 → ℝ) (X Y : ℝ) :
    let a := X+w 1*Y
    let b := w 2*Y
    binaryCubicValue (ellipticRawCubic (ellipticNonlinearJetChart w)) X Y =
      w 5*(a^3-3*a*b^2)+w 6*(3*a^2*b-b^3)+(w 7*a+w 8*b)*(a^2+b^2) := by
  dsimp [binaryCubicValue,ellipticRawCubic,ellipticNonlinearJetChart,ellipticJetChart]
  ring

private theorem normal_quartic_value (w : Fin 12 → ℝ) (X Y : ℝ) :
    let a := X+w 1*Y
    let b := w 2*Y
    binaryQuarticValue (ellipticRawQuartic (ellipticNonlinearJetChart w)) X Y =
      w 0*(a^2+b^2)^2+w 3*(a^4-6*a^2*b^2+b^4)+w 4*(4*a^3*b-4*a*b^3) := by
  dsimp [binaryQuarticValue,ellipticRawQuartic,ellipticNonlinearJetChart,ellipticJetChart]
  ring

private theorem normal_frame_diagonal (T : TaylorParent 2) {x : Fin 2 → ℝ} (hx : ‖x‖ < (T.L:ℝ))
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt T.f p (realSlice x))
    (s d X Y : ℝ) (k : ℕ) :
    (k.factorial:ℝ)*directionalCoeff (vertexFrameSeries p ![1,0] (ellipticNormalVertical s d)) (realSlice ![X,Y]) k =
      iteratedFDeriv ℝ k (realChartValue T.f) x (fun _ ↦ (X-s*Y/d) • (![1,0] : Fin 2 → ℝ)+(Y/d) • ![0,1]) := by
  have hv : X • (![1,0] : Fin 2 → ℝ)+Y • ellipticNormalVertical s d =
      (X-s*Y/d) • (![1,0] : Fin 2 → ℝ)+(Y/d) • ![0,1] := by
    ext i; fin_cases i <;> simp [ellipticNormalVertical,smul_eq_mul] <;> ring
  simpa only [cons_val_zero,cons_val_one,head_cons,hv] using
    vertex_frame_diagonal T hx hp ![1,0] (ellipticNormalVertical s d) ![X,Y] k

theorem elliptic_normal_frame_directions (T : TaylorParent 2) {x : Fin 2 → ℝ} (hx : ‖x‖ < (T.L:ℝ))
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt T.f p (realSlice x))
    (w : Fin 12 → ℝ) (hw : ellipticNonlinearJetChart w=ellipticMeasuredRows (realChartValue T.f) x)
    (hd : w 2 ≠ 0) (X Y : ℝ) :
    let v := vertexFrameSeries p ![1,0] (ellipticNormalVertical (w 1) (w 2))
    directionalCoeff v (realSlice ![X,Y]) 3 =
      w 5*(X^3-3*X*Y^2)+w 6*(3*X^2*Y-Y^3)+(w 7*X+w 8*Y)*(X^2+Y^2) ∧
    directionalCoeff v (realSlice ![X,Y]) 4 =
      w 0*(X^2+Y^2)^2+w 3*(X^4-6*X^2*Y^2+Y^4)+w 4*(4*X^3*Y-4*X*Y^3) := by
  intro v
  let X' := X-w 1*Y/w 2
  let Y' := Y/w 2
  have ha : X'+w 1*Y'=X := by dsimp [X',Y']; ring
  have hb : w 2*Y'=Y := by dsimp [Y']; field_simp
  have hdir := normal_frame_diagonal T hx hp (w 1) (w 2) X Y
  have hf := analytic_realChartValue hp.analyticAt
  obtain ⟨h₃,h₄⟩ := elliptic_measured_vertex_rows (realChartValue T.f) x
  rw [←hw] at h₃ h₄
  have hc := vertex_cubic_value hf (![1,0]) (![0,1]) X' Y'
  have hq := vertex_quartic_value hf (![1,0]) (![0,1]) X' Y'
  rw [←h₃,normal_cubic_value,ha,hb,←hdir 3] at hc
  rw [←h₄,normal_quartic_value,ha,hb,←hdir 4] at hq
  norm_num [Nat.factorial] at hc hq
  exact ⟨hc.symm,hq.symm⟩

theorem elliptic_normal_frame_quadratic (T : TaylorParent 2) {x : Fin 2 → ℝ} (hx : ‖x‖ < (T.L:ℝ))
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt T.f p (realSlice x))
    (w : Fin 12 → ℝ) (hw : ellipticNonlinearJetChart w=ellipticMeasuredRows (realChartValue T.f) x)
    (hd : w 2 ≠ 0) :
    let v := vertexFrameSeries p ![1,0] (ellipticNormalVertical (w 1) (w 2))
    realBinaryRow v 2 = C (w 11)*(1+Polynomial.X^2)+circleHarmonic 2 (w 9) (w 10) := by
  intro v
  let f := realChartValue T.f
  let b := vertexJets f ![1,0] ![0,1] 2 x
  have H := vertex_output_rows f x
  have h₀ : (Pi.single (0:Fin 2) (1:ℝ))=![1,0] := by ext i; fin_cases i <;> simp
  have h₁ : (Pi.single (1:Fin 2) (1:ℝ))=![0,1] := by ext i; fin_cases i <;> simp
  simp only [h₀,h₁,binaryOutputEquiv_values] at H
  have he : (fun i : Fin 3 ↦ ellipticNonlinearJetChart w ⟨i.val,by omega⟩) = b := by
    rw [hw]
    have HH := congrArg (fun z : BinaryJetBlocks ↦ z.1) H
    exact (show (fun i : Fin 3 ↦ ellipticMeasuredRows f x ⟨i.val,by omega⟩)=_ by ext i; fin_cases i <;> rfl).trans HH
  have hval (X Y : ℝ) : b 0*X^2+b 1*X*Y+b 2*Y^2 =
      iteratedFDeriv ℝ 2 f x (fun _ ↦ X • (![1,0] : Fin 2 → ℝ)+Y • ![0,1])/2 := by
    rw [vertex_diagonal_expansion (analytic_realChartValue hp.analyticAt) ![1,0] ![0,1] X Y 2]
    norm_num [b,Finset.sum_range_succ,Nat.choose,vertexJets,vertexRows,Nat.factorial] <;> ring
  apply Polynomial.funext; intro u
  let X' := u-w 1*1/w 2
  let Y' := 1/w 2
  have ha : X'+w 1*Y'=u := by dsimp [X',Y']; ring
  have hb : w 2*Y'=1 := by dsimp [Y']; field_simp
  have halg (X Y : ℝ) : b 0*X^2+b 1*X*Y+b 2*Y^2 =
      w 11*((X+w 1*Y)^2+(w 2*Y)^2)+w 9*((X+w 1*Y)^2-(w 2*Y)^2)+w 10*(2*(X+w 1*Y)*(w 2*Y)) := by
    rw [←he]
    dsimp [ellipticNonlinearJetChart,ellipticJetChart]; ring
  have h := hval X' Y'
  rw [halg,ha,hb,←normal_frame_diagonal T hx hp (w 1) (w 2) u 1 2] at h
  norm_num [Nat.factorial] at h
  rw [realBinaryRow_eval]
  change directionalCoeff (vertexFrameSeries p _ _) _ 2 = _
  rw [←h]
  simp [circleHarmonic,circleHarmonicPair]; ring

theorem elliptic_normal_frame_rows (T : TaylorParent 2) {x : Fin 2 → ℝ} (hx : ‖x‖ < (T.L:ℝ))
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt T.f p (realSlice x))
    (w : Fin 12 → ℝ) (hw : ellipticNonlinearJetChart w=ellipticMeasuredRows (realChartValue T.f) x)
    (hd : w 2 ≠ 0) (h₇ : w 7 = 0) (h₈ : w 8 = 0) :
    let v := vertexFrameSeries p ![1,0] (ellipticNormalVertical (w 1) (w 2))
    realBinaryRow v 3 = circleHarmonic 3 (w 5) (w 6) ∧
    realBinaryRow v 4 = C (w 0)*(1+Polynomial.X^2)^2 + circleHarmonic 4 (w 3) (w 4) := by
  intro v
  constructor
  · apply Polynomial.funext; intro u
    rw [realBinaryRow_eval,(elliptic_normal_frame_directions T hx hp w hw hd u 1).1,h₇,h₈]
    simp [circleHarmonic,circleHarmonicPair]
    ring
  · apply Polynomial.funext; intro u
    rw [realBinaryRow_eval,(elliptic_normal_frame_directions T hx hp w hw hd u 1).2]
    simp [circleHarmonic,circleHarmonicPair]
    ring

/-- Moving the radial amplitude and both fourth harmonics by at most θ moves
every coefficient of the normalized quartic by at most 8θ. -/
theorem elliptic_normal_quartic_closeness {γ a b θ : ℝ} (h₀ : |γ-1/4| ≤ θ)
    (h₁ : |a| ≤ θ) (h₂ : |b| ≤ θ) (i : ℕ) :
    ‖(C γ*(1+Polynomial.X^2)^2+circleHarmonic 4 a b-roundQuarticRow).coeff i‖ ≤ 8*θ := by
  have H : C γ*(1+Polynomial.X^2)^2+circleHarmonic 4 a b-roundQuarticRow =
      monomial 4 (γ-1/4+a)+monomial 3 (4*b)+monomial 2 (2*(γ-1/4)-6*a)+
      monomial 1 (-4*b)+monomial 0 (γ-1/4+a) := by
    apply Polynomial.funext; intro z
    simp [circleHarmonic,circleHarmonicPair,roundQuarticRow,eval_monomial]
    ring
  rw [H]
  have hθ := (abs_nonneg _).trans h₁
  obtain ⟨hl,hu⟩ := abs_le.mp h₀
  obtain ⟨hal,hau⟩ := abs_le.mp h₁
  obtain ⟨hbl,hbu⟩ := abs_le.mp h₂
  by_cases hi : i ≤ 4
  · interval_cases i <;> norm_num [coeff_monomial,Real.norm_eq_abs,abs_le] <;>
      (try constructor) <;> linarith only [hl,hu,hal,hau,hbl,hbu,h₂,hθ]
  · simp only [coeff_add,coeff_monomial]
    simp (disch := omega) only [if_neg,add_zero,norm_zero]
    linarith only [hθ]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
