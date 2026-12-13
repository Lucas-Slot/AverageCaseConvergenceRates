import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticVaryingCubicTrace
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellMoving
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.MovingRealWindowStability

/-! The normal coordinates use exactly the cubic and quartic coefficients
measured by the physical Gaussian Taylor chart, in descending powers of x. -/

noncomputable section

open Set Metric Polynomial
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def ellipticMeasuredRows (f : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : Fin 12 → ℝ :=
  fun i ↦ binaryTaylorRow i f x

theorem elliptic_measured_vertex_rows (f : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    ellipticRawCubic (ellipticMeasuredRows f x) = vertexJets f ![1,0] ![0,1] 3 x ∧
    ellipticRawQuartic (ellipticMeasuredRows f x) = vertexJets f ![1,0] ![0,1] 4 x := by
  have H := vertex_output_rows f x
  have h₀ : (Pi.single (0:Fin 2) (1:ℝ))=![1,0] := by ext i; fin_cases i <;> simp
  have h₁ : (Pi.single (1:Fin 2) (1:ℝ))=![0,1] := by ext i; fin_cases i <;> simp
  simp only [h₀,h₁,binaryOutputEquiv_values] at H
  constructor
  · have hh := congrArg (fun z : BinaryJetBlocks ↦ z.2.1) H
    exact (show ellipticRawCubic (ellipticMeasuredRows f x) = _ by ext i; fin_cases i <;> rfl).trans hh
  · have hh := congrArg (fun z : BinaryJetBlocks ↦ z.2.2) H
    exact (show ellipticRawQuartic (ellipticMeasuredRows f x) = _ by ext i; fin_cases i <;> rfl).trans hh

theorem ellipticMeasuredRows_continuousAt {f : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ} (hf : AnalyticAt ℝ f x) :
    ContinuousAt (ellipticMeasuredRows f) x := by
  let join (w : BinaryJetBlocks) : Fin 12 → ℝ :=
    ![w.1 0,w.1 1,w.1 2,w.2.1 0,w.2.1 1,w.2.1 2,w.2.1 3,w.2.2 0,w.2.2 1,w.2.2 2,w.2.2 3,w.2.2 4]
  have hc : Continuous join := by
    apply continuous_pi; intro i; fin_cases i <;> simp [join] <;> fun_prop
  have he : ellipticMeasuredRows f = join ∘ movingRealRows f := by
    ext y i; simp only [Function.comp_apply,movingRealRows,binaryOutputEquiv_values]
    fin_cases i <;> rfl
  rw [he]
  exact hc.continuousAt.comp (movingRealRows_continuousAt hf)

theorem elliptic_fixed_measured_trace {f : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ} (hf : AnalyticAt ℝ f x) :
    ellipticNormalTraceOperator 0 1 (ellipticRawCubic (ellipticMeasuredRows f x)) = ellipticCenterField f x := by
  have H := vertexJets_reverse hf (![0,1]) (![1,0]) 3
  ext i
  rw [ellipticNormalTraceOperator_apply,(elliptic_measured_vertex_rows f x).1]
  fin_cases i <;> simp [ellipticCubicCoordinates,ellipticUnshearCubic,ellipticCenterField,ellipticTraceRows,H,Fin.rev]

theorem elliptic_measured_quartic_closeness {f : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ} (hf : AnalyticAt ℝ f x)
    {η : ℝ} (h : ‖ellipticRawQuartic (ellipticMeasuredRows f x)-ellipticQuarticChart ellipticRoundParameters‖ ≤ η) :
    ∀ i : Fin 5, |vertexJets f ![0,1] ![1,0] 4 x i - roundQuarticRow.coeff i| ≤ η := by
  intro i
  have hr := vertexJets_reverse hf (![0,1]) (![1,0]) 4 i
  have href : ellipticQuarticChart ellipticRoundParameters i.rev = roundQuarticRow.coeff i := by
    fin_cases i <;> norm_num [ellipticQuarticChart_round,roundQuarticRow,coeff_monomial,Fin.rev]
  rw [hr,←(elliptic_measured_vertex_rows f x).2,←href]
  exact (norm_le_pi_norm _ i.rev).trans h

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
