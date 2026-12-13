import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexPolarization
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TrueJetBlockVolume
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TargetDiskDerivatives

/-! Identification of the measured cubic and quartic output slots with the
real Taylor tensors in each selected angular frame. -/

noncomputable section
open Set Matrix Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem vertex_output_rows (f : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    let a : Fin 2 → ℝ := Pi.single 0 1
    let b : Fin 2 → ℝ := Pi.single 1 1
    binaryOutputEquiv (fun j ↦ binaryTaylorRow j f x) =
      (vertexJets f a b 2 x, vertexJets f a b 3 x, vertexJets f a b 4 x) := by
  intro a b
  rw [binaryOutputEquiv_values]
  apply Prod.ext
  · ext1 i
    fin_cases i <;> apply congrArg₂ (· / ·) _ rfl <;> apply congrArg (iteratedFDeriv ℝ 2 f x) <;>
      ext1 j <;> fin_cases j <;> rfl
  · apply Prod.ext
    · ext1 i
      fin_cases i <;> apply congrArg₂ (· / ·) _ rfl <;> apply congrArg (iteratedFDeriv ℝ 3 f x) <;>
        ext1 j <;> fin_cases j <;> rfl
    · ext1 i
      fin_cases i <;> apply congrArg₂ (· / ·) _ rfl <;> apply congrArg (iteratedFDeriv ℝ 4 f x) <;>
        ext1 j <;> fin_cases j <;> rfl

theorem vertex_output_complex_rows {f : (Fin 2 → ℂ) → ℂ} {U : Set (Fin 2 → ℂ)}
    (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U) {x : Fin 2 → ℝ} (hx : realSlice x ∈ U) :
    let a : Fin 2 → ℝ := Pi.single 0 1
    let b : Fin 2 → ℝ := Pi.single 1 1
    binaryOutputEquiv (fun j ↦ (binaryComplexRow j f (realSlice x)).re) =
      (vertexJets (realChartValue f) a b 2 x, vertexJets (realChartValue f) a b 3 x,
        vertexJets (realChartValue f) a b 4 x) := by
  simp_rw [binaryComplexRow_real hU hf x hx]
  exact vertex_output_rows (realChartValue f) x

private theorem vertex_coordinate_vector (X Y : ℝ) :
    X • (Pi.single (0 : Fin 2) (1 : ℝ)) + Y • Pi.single 1 1 = ![X,Y] := by
  ext i
  fin_cases i <;> simp [Pi.single_apply]

theorem vertex_output_cubic {f : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ} (hf : AnalyticAt ℝ f x)
    (e n : Fin 2 → ℝ) (X Y : ℝ) :
    let C := (binaryOutputEquiv (fun j ↦ binaryTaylorRow j f x)).2.1
    binaryCubicValue (vertexJets f e n 3 x) X Y =
      binaryCubicValue C (X*e 0+Y*n 0) (X*e 1+Y*n 1) := by
  intro C
  have he : X • e + Y • n = ![X*e 0+Y*n 0, X*e 1+Y*n 1] := by
    ext i; fin_cases i <;> rfl
  dsimp only [C]
  rw [vertex_output_rows, vertex_cubic_value hf, vertex_cubic_value hf, vertex_coordinate_vector, he]

theorem vertex_output_quartic {f : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ} (hf : AnalyticAt ℝ f x)
    (e n : Fin 2 → ℝ) (X Y : ℝ) :
    let Q := (binaryOutputEquiv (fun j ↦ binaryTaylorRow j f x)).2.2
    binaryQuarticValue (vertexJets f e n 4 x) X Y =
      binaryQuarticValue Q (X*e 0+Y*n 0) (X*e 1+Y*n 1) := by
  intro Q
  have he : X • e + Y • n = ![X*e 0+Y*n 0, X*e 1+Y*n 1] := by
    ext i; fin_cases i <;> rfl
  dsimp only [Q]
  rw [vertex_output_rows, vertex_quartic_value hf, vertex_quartic_value hf, vertex_coordinate_vector, he]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
