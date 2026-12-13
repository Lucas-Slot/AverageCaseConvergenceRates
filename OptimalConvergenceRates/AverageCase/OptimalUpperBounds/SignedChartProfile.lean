import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedChartJacobian
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ProjectedJetWindow

/-! The signed chart of the sampled residual in absolute physical units.
Its normalized objective and Taylor rows are independent of the reference parent. -/

noncomputable section
open Set Metric MeasureTheory Complex
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def SampledPlanarResidual.signedProfile {h d : ℕ} {a δ c B R t H J M Q V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
    {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
    (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
    {r j : ℝ} (hr : 0 < r) (hj : 0 < j) (A e : ℝ) (z : Fin 2 → ℂ) :=
  ((a^4/(A*r^4) : ℝ) : ℂ)*S.b (complexFrame
    (signedChartFrame (show r/(a*j) ≠ 0 by positivity) hj.ne' e) z)

theorem SampledPlanarResidual.targetSection_signed {h d : ℕ} {a b δ c B R t H J M Q V : ℝ}
    (ha : 0 < a) {hb : 0 < b} {hδ : 0 < δ} {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)}
    {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
    (S : SampledPlanarResidual F p U P b δ hb hδ c B R t H J M Q V)
    {r j A : ℝ} (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (e : ℝ) :
    S.targetSection a (signedChartFrame (show r/(a*j) ≠ 0 by positivity) hj.ne' e)
      (2/(δ^2*A*r^4)) = S.signedProfile hr hj A e := by
  funext z
  unfold targetSection signedProfile
  have hm : 2/(δ^2*A*r^4)/(2/(δ^2*b^4)) = b^4/(A*r^4) := by field_simp
  rw [hm,signedChartFrame_complex,signedChartFrame_complex]
  congr 2
  have hs : ((a/b : ℝ) : ℂ)*((r/(a*j) : ℝ) : ℂ) = ((r/(b*j) : ℝ) : ℂ) := by
    rw [←Complex.ofReal_mul]
    congr 1
    field_simp
  ext i
  push_cast at hs
  fin_cases i <;> simp [smul_eq_mul,←mul_assoc,hs]

theorem signed_frame_protected {r l a j e P₀ η : ℝ} (hr : 0 < r) (hl : 0 < l) (hla : l ≤ a)
    (hj : 0 < j) (hP : 0 ≤ P₀) (hsmall : r/(l*j)*(1+j+|e|)*(P₀+5) ≤ η) :
    ∀ z ∈ ball (0 : Fin 2 → ℂ) (P₀+5), ‖complexFrame
      (signedChartFrame (show r/(a*j) ≠ 0 from (div_pos hr (mul_pos (hl.trans_le hla) hj)).ne') hj.ne' e) z‖ ≤ η := by
  intro z hz
  have hscale := div_le_div_of_nonneg_left hr.le (mul_pos hl hj) (mul_le_mul_of_nonneg_right hla hj.le)
  exact (signedChartFrame_norm (div_pos hr (mul_pos (hl.trans_le hla) hj)) hj e z).trans
    ((mul_le_mul (mul_le_mul_of_nonneg_right hscale (by positivity)) (mem_ball_zero_iff.mp hz).le
      (norm_nonneg _) (by positivity)).trans hsmall)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
