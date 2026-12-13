import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ParentChartTensors
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ChartLinearError
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StationaryParabola

/-! Quadratic accuracy of the parent hard-gradient linearization under
the anisotropic translation of a flag box. -/

noncomputable section
open Set Metric Complex Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds



theorem parent_gradient_variation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {M : ℝ} (hf : AnalyticOnNhd ℂ f (closedBall 0 (1/4:ℝ)))
    (hb : ∀ z ∈ closedBall 0 (1/4:ℝ), ‖f z‖ ≤ M) {v : E} (hv : ‖v‖ ≤ 1/16) :
    ‖fderiv ℂ f v-(fderiv ℂ f 0+(fderiv ℂ (fderiv ℂ f) 0) v)‖ ≤ 4096*M*‖v‖^2 := by
  let R : NNReal := 1/8
  have hR : 0 < R := by dsimp [R]; norm_num
  have he : (R:ℝ)=1/8 := by norm_num [R]
  have hsub : closedBall (0:E) R ⊆ closedBall 0 (1/4:ℝ) := closedBall_subset_closedBall (by rw [he]; norm_num)
  have hb' (z : E) (hz : z ∈ closedBall 0 R) : ‖fderiv ℂ f z‖ ≤ 32*M := by
    have H := chart_fderiv_bound (by norm_num : (0:ℝ)<1/16) (fun u hu ↦ hf u (ball_subset_closedBall hu))
      (fun u hu ↦ hb u (ball_subset_closedBall hu)) (z := z)
    apply (H (mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hz,he]))).trans_eq
    ring
  apply (chart_linear_error hR (fun z hz ↦ (hf z (hsub hz)).fderiv) hb' v (by rw [he]; linarith)).trans_eq
  rw [he]
  ring

theorem translated_hard_gradient {n : ℕ} {f : (Fin n → ℂ) → ℂ} {M B H σ : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 (1/4:ℝ))) (hb : ∀ z ∈ closedBall 0 (1/4:ℝ), ‖f z‖ ≤ M)
    (hM : 0 ≤ M) (hB : 0 ≤ B) (hσ : 0 ≤ σ) {v : Fin n → ℂ} (hv : ‖v‖ ≤ B*σ)
    (hsmall : B*σ ≤ 1/16) (i : Fin n) (hv' : ‖v i‖ ≤ H*σ^2) {d₀ : ℂ}
    (hgrad : fderiv ℂ f 0 (Pi.single i 1)=0)
    (hhess : fderiv ℂ (fderiv ℂ f) 0 v (Pi.single i 1)=d₀*v i) :
    ‖fderiv ℂ f v (Pi.single i 1)‖ ≤ (4096*M*B^2+‖d₀‖*H)*σ^2 := by
  let e : Fin n → ℂ := Pi.single i 1
  let D := fderiv ℂ f v-(fderiv ℂ f 0+(fderiv ℂ (fderiv ℂ f) 0) v)
  have h := (D.le_opNorm e).trans (mul_le_mul_of_nonneg_right (parent_gradient_variation hf hb (hv.trans hsmall)) (norm_nonneg _))
  have hn : ‖e‖=1 := by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro j
      by_cases hj : i=j <;> simp [e,Pi.single_apply,hj]
    · simpa [e] using (norm_le_pi_norm e i)
  rw [hn,mul_one] at h
  have he : D e=fderiv ℂ f v e-d₀*v i := by
    change fderiv ℂ f v e-(fderiv ℂ f 0 (Pi.single i 1)+fderiv ℂ (fderiv ℂ f) 0 v (Pi.single i 1))=_
    rw [hgrad,hhess,zero_add]
  rw [he] at h
  have H' := norm_add_le (fderiv ℂ f v e-d₀*v i) (d₀*v i)
  rw [sub_add_cancel,norm_mul] at H'
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2) (by positivity : 0 ≤ 4096*M)
  have h₂ := mul_le_mul_of_nonneg_left hv' (norm_nonneg d₀)
  change ‖fderiv ℂ f v e‖ ≤ _
  nlinarith only [H',h,h₁,h₂]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
