import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedSampledQuarticRow
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RoundQuarticNeighborhood
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedSquarefreeNeighborhood

/-! Fixed chart coordinates around a positive square limit on the actual Gaussian sample. -/

noncomputable section

open Set Metric Complex Polynomial Matrix
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem SampledPlanarResidual.adjusted_quartic_row {h d : ℕ} {a δ c B R t H J M Q V : ℝ}
    {ha : 0 < a} {hδ : 0 < δ} {x : Fin (3+h) → ℝ} {U : ChartFrame (3+h)}
    {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
    (S : SampledPlanarResidual F x U P a δ ha hδ c B R t H J M Q V)
    {r j A k B' : ℝ} (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (hk : 0 < k) (hB' : 0 < B')
    (e s : ℝ) (ht : 0 < t) :
    (movingRealRows (realChartValue (S.signedProfile hr (mul_pos hj hk) (A*B') (e+j*s))) 0).2.2 =
      shearBinQuartic (movingRealRows (realChartValue (S.signedProfile hr hj A e)) 0).2.2 B' k s := by
  rw [S.signed_quartic_row hr (mul_pos hj hk) (mul_pos hA hB') _ ht,
    S.signed_quartic_row hr hj hA _ ht,shearBinQuartic_comp _ hA hj hB' hk]

/-- The extra chart is fixed by the limiting quartic. All actual samples in a
single coefficient ball obey the round Taylor coefficient test in that chart. -/
theorem signed_positive_square_neighborhood {q : Fin 5 → ℝ} {b k : ℝ} (hq : 0 < q 0)
    (hk : 0 < k) (hs : ∀ X Y, binaryQuarticValue q X Y = q 0*((X+b*Y)^2+(k*Y)^2)^2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Rq > 0, ∀ {h d : ℕ} {a δ c B R t H J M Q V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
      {x : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)}
      {P : StoppingInput (3+h)} (S : SampledPlanarResidual F x U P a δ ha hδ c B R t H J M Q V)
      {r j A : ℝ} (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (e : ℝ), 0 < t → 0 ≤ M →
      ‖(movingRealRows (realChartValue (S.signedProfile hr hj A e)) 0).2.2-q‖ < Rq →
      ∀ p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ,
      HasFPowerSeriesAt (S.signedProfile hr (mul_pos hj hk) (A*(4*q 0)) (e+j*(-b))) p 0 →
      ∀ i, ‖(realBinaryRow p 4 - roundQuarticRow).coeff i‖ ≤ ε := by
  obtain ⟨Rq,hRq,Hq⟩ := round_quartic_model_neighborhood hq hk hs hε
  refine ⟨Rq,hRq,?_⟩
  intro h d a δ c B R t H J M Q V ha hδ x U F P S r j A hr hj hA e ht hM hnear p hp
  have hB : 0 < 4*q 0 := by positivity
  obtain ⟨T,hT⟩ := S.exists_signed_parent hr (mul_pos hj hk) (mul_pos hA hB) (e+j*(-b)) hM ht
  have hrow := S.adjusted_quartic_row hr hj hA hk hB e (-b) ht
  have hε' := Hq _ hnear
  rw [← hrow,← hT] at hε'
  have hz : realSlice (0 : Fin 2 → ℝ) = 0 := by ext i; simp [realSlice]
  have hx : ‖(0 : Fin 2 → ℝ)‖ < (T.L:ℝ) := by simpa using T.radius_pos
  rw [← hT] at hp
  have hc := T.measured_quartic_near hx (hz.symm ▸ hp)
    (q := roundQuarticCoefficients) (by norm_num [roundQuarticCoefficients]) hε.le hε'.le
  simpa only [roundQuarticCoefficients_polynomial] using hc

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
