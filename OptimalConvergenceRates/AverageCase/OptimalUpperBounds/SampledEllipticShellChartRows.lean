import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellChartVolume
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.BinaryJetTranslation

/-! # Evaluation of the elliptic chart in the observed Kostlan output rows -/

noncomputable section
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- The twelve reconstructed raw coefficients, ordered exactly as in the
Gaussian observations, evaluate to the elliptic polynomial pulled back by
its shear and scale. -/
theorem elliptic_chart_binary_rows (w : Fin 12 → ℝ) (x y : ℝ) :
    let X := x+w 1*y
    let Y := w 2*y
    ∑ i : Fin 12, ellipticNonlinearJetChart w i * x^(binaryJetPowers i).1 * y^(binaryJetPowers i).2 =
      w 0*(X^2+Y^2)^2 + w 3*(X^4-6*X^2*Y^2+Y^4) + w 4*(4*X^3*Y-4*X*Y^3) +
      (w 7*X+w 8*Y)*(X^2+Y^2) + w 5*(X^3-3*X*Y^2) + w 6*(3*X^2*Y-Y^3) +
      w 11*(X^2+Y^2) + w 9*(X^2-Y^2) + w 10*(2*X*Y) := by
  intro X Y
  simp [Fin.sum_univ_succ,binaryJetPowers,ellipticNonlinearJetChart,ellipticJetChart,X,Y]
  <;> ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
