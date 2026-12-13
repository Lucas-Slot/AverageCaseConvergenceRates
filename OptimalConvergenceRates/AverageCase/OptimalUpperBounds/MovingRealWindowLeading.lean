import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.MovingRealWindowSample

/-! The leading slot in a signed chart is the original leading fourth derivative divided
by the selected amplitude. The shear and minor scale cancel in this direction. -/

noncomputable section

open Set Metric
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private abbrev Plane := Fin 2 → ℝ

theorem movingRealRows_leading (f : Plane → ℝ) (x : Plane) :
    (movingRealRows f x).2.2 0 = unitWellCoeff f x (Pi.single 0 1) 0 4 := by
  rw [movingRealRows, vertex_output_rows, unitWellCoeff_pure]
  exact vertexJets_pure f x (Pi.single 0 1) (Pi.single 1 1) 4

theorem SampledPlanarResidual.signed_leading_quartic {h d : ℕ} {a δ c B R t H J M Q V : ℝ}
    {ha : 0 < a} {hδ : 0 < δ} {p : Fin (3 + h) → ℝ} {U : ChartFrame (3 + h)}
    {F : Form ((3 + h) + 1) (2 * d)} {P : StoppingInput (3 + h)}
    (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
    {r j A : ℝ} (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (b : ℝ) :
    (movingRealRows (realChartValue (S.signedProfile hr hj A b)) 0).2.2 0 =
      (movingRealRows (realChartValue S.b) 0).2.2 0 / A := by
  let u : Plane := Pi.single 0 1
  have hz : signedFifthDirection j b 0 = 0 := by ext i; fin_cases i <;> simp [signedFifthDirection]
  have hu : signedFifthDirection j b u = j • u := by
    ext i
    fin_cases i <;> simp [u, signedFifthDirection, Pi.single_apply]
  rw [movingRealRows_leading, movingRealRows_leading]
  change unitWellCoeff _ 0 u 0 4 = unitWellCoeff _ 0 u 0 4 / A
  rw [signed_pure_order S hr hj hA b 0 u 4, hz, smul_zero, hu, unitWellCoeff_pure, unitWellCoeff_pure]
  rw [(iteratedFDeriv ℝ 4 (realChartValue S.b) 0).map_smul_univ (fun _ ↦ j) (fun _ ↦ u)]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  field_simp
  <;> ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
