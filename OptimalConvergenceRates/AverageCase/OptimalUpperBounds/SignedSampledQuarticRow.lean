import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.MovingRealWindowLeading
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedFifthWindowCosts
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedQuarticFamily

/-! The five measured quartic coefficients after an actual signed change of frame. -/

noncomputable section

open Set Metric Complex Matrix
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem SampledPlanarResidual.signed_quartic_row {h d : ℕ} {a δ c B R t H J M Q V : ℝ}
    {ha : 0 < a} {hδ : 0 < δ} {x : Fin (3+h) → ℝ} {U : ChartFrame (3+h)}
    {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
    (S : SampledPlanarResidual F x U P a δ ha hδ c B R t H J M Q V)
    {r j A : ℝ} (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (e : ℝ) (ht : 0 < t) :
    (movingRealRows (realChartValue (S.signedProfile hr hj A e)) 0).2.2 =
      shearBinQuartic (movingRealRows (realChartValue S.b) 0).2.2 A j e := by
  let T := signedChartFrame (show r/(a*j) ≠ 0 by positivity) hj.ne' e
  have hz : realSlice (0 : Fin 2 → ℝ) = 0 := by ext i; simp [realSlice]
  have hfb := S.analytic_section 0 (mem_ball_self ht)
  have hc : AnalyticAt ℂ S.b (complexFrame T 0) := by simpa using hfb
  have hf : AnalyticAt ℂ (S.signedProfile hr hj A e) 0 :=
    analyticAt_const.mul (hc.comp ((complexFrame T).analyticAt 0))
  have hs : AnalyticAt ℝ (realChartValue (S.signedProfile hr hj A e)) 0 := analytic_realChartValue (hz.symm ▸ hf)
  have hb : AnalyticAt ℝ (realChartValue S.b) 0 := analytic_realChartValue (hz.symm ▸ hfb)
  have hd : signedFifthDirection j e 0 = 0 := by
    ext i
    fin_cases i <;> simp [signedFifthDirection]
  apply binaryQuarticValue_ext
  intro X Y
  let v : Fin 2 → ℝ := ![X,Y]
  let w := signedFifthDirection j e v
  rw [shearBinQuartic_value _ hA hj]
  change binaryQuarticValue _ (v 0) (v 1) = binaryQuarticValue _ (w 0) (w 1)/(A*j^4)
  unfold movingRealRows
  have hvs := (unitWellCoeff_output_quartic hs v).symm
  have hwb := (unitWellCoeff_output_quartic hb w).symm
  rw [show binaryQuarticValue _ (v 0) (v 1) = _ from hvs,show binaryQuarticValue _ (w 0) (w 1) = _ from hwb,
    signed_pure_order S hr hj hA e 0 v 4,hd,smul_zero]
  dsimp only [w]
  field_simp <;> ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
