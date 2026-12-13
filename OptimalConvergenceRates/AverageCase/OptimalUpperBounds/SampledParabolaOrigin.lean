import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledParabolaTensors

/-! Quantitative displacement from the stationary point to the center of the
enlarged flag. Both the hard graph and all five ambient Taylor tensors use
the same physical parent coordinates. -/

noncomputable section

open Set Metric Complex Finset
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem chart_tensor_variation {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {f : E → F} {R M : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (ball 0 R)) (hM : ∀ z ∈ ball 0 R, ‖f z‖ ≤ M)
    {x y : E} (hx : ‖x‖ ≤ R/4) (hy : ‖y‖ ≤ R/4) (k : ℕ) (hk : k ≤ 5) :
    ‖iteratedFDeriv ℂ k f y-iteratedFDeriv ℂ k f x‖ ≤ ((16/R)*(32/R)^k*M)*‖y-x‖ := by
  let T := iteratedFDeriv ℂ k f
  have hmid : R/2 ≤ R-(k:ℝ)*(R/16) := by
    have hk' : (k:ℝ) ≤ 5 := by exact_mod_cast hk
    nlinarith only [mul_le_mul_of_nonneg_right hk' hR.le,hR]
  have h₁ : AnalyticOnNhd ℂ T (ball 0 (R/2)) := (hf.iteratedFDeriv k).mono (ball_subset_ball (by linarith))
  have h₂ (z : E) (hz : z ∈ ball 0 (R/2)) : ‖T z‖ ≤ (32/R)^k*M := by
    have H := chart_iteratedFDeriv_bound (by positivity : 0 < R/16) hf hM k (ball_subset_ball hmid hz)
    simpa only [show 2/(R/16)=32/R by ring] using H
  have H := chart_variation (by positivity : 0 < R/8) h₁ h₂
    (mem_ball_zero_iff.mpr (by linarith only [hx,hR] : ‖x‖ < R/2-R/8))
    (mem_ball_zero_iff.mpr (by linarith only [hy,hR] : ‖y‖ < R/2-R/8))
  apply H.trans_eq
  ring

variable {h d : ℕ} {a δ c B R t H J M Q V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
    {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}

theorem sampled_curve_coeff_bounds (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
    (hJ : 0 ≤ J) (hσ : P.r/a < t) (u : Fin 2 → ℝ) {s : FormalMultilinearSeries ℂ ℂ (Fin (1+h) → ℂ)}
    (hs : HasFPowerSeriesAt (S.G ∘ physicalSoftLine u) s 0) :
    ‖s.coeff 1‖ ≤ 4*J*(P.r/a)*(1+‖u‖) ∧ ‖s.coeff 2‖ ≤ 4*J*(1+‖u‖)^2 := by
  let σ := P.r/a
  have hσ₀ : 0 < σ := div_pos P.threshold_pos ha
  let ρ := σ/(1+‖u‖)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  let R₀ : NNReal := ⟨ρ,hρ.le⟩
  let v := physicalSoftLine u
  have hball (z : ℂ) (hz : z ∈ closedBall 0 (R₀:ℝ)) : ‖v z‖ ≤ σ := by
    change ‖z • realSlice u‖ ≤ σ
    rw [norm_smul,norm_realSlice_eq]
    have H := (le_div_iff₀ (by positivity : 0 < 1+‖u‖)).mp (mem_closedBall_zero_iff.mp hz : ‖z‖ ≤ ρ)
    linarith only [H,norm_nonneg z]
  have H := directional_taylor_control hs (show 0 < R₀ from hρ)
    (fun z hz ↦ ((S.graph_analytic _ (mem_ball_zero_iff.mpr ((hball z hz).trans_lt hσ))).comp
      (v.analyticAt _)).differentiableAt.differentiableWithinAt)
    (M := 4*J*σ^2) (fun z hz ↦ (S.graph_bound _ (mem_ball_zero_iff.mpr ((hball z hz).trans_lt hσ))).trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add_right (hball z hz) σ) 2) hJ).trans_eq (by ring))) (1:ℂ)
  have h (k : ℕ) : ‖s.coeff k‖ ≤ 4*J*σ^2*((1+‖u‖)/σ)^k := by
    have hh := H.1 k
    change ‖s.coeff k‖ ≤ 4*J*σ^2*(‖(1:ℂ)‖/(σ/(1+‖u‖)))^k at hh
    simpa only [norm_one,one_div,inv_div] using hh
  constructor
  · apply (h 1).trans_eq
    change _ = 4*J*σ*(1+‖u‖)
    field_simp
    <;> ring
  · apply (h 2).trans_eq
    field_simp
    <;> ring

theorem sampled_stationary_tensor_displacement (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
    (hR : 0 < R) (ht : 0 < t) (hM : 0 ≤ M) :
    let b := min R (t/8)
    let σ := P.r/a
    J*σ^2 ≤ b/4 →
    ∀ k ≤ 5, ‖iteratedFDeriv ℂ k S.normalizedObjective (0,S.G 0)-iteratedFDeriv ℂ k S.normalizedObjective 0‖ ≤
      ((16/b)*(32/b)^k*M)*J*σ^2 := by
  intro b σ hsep k hk
  have hb : 0 < b := lt_min hR (by positivity)
  have h₀ : ‖S.G 0‖ ≤ J*σ^2 := by simpa only [norm_zero,add_zero] using S.graph_bound 0 (mem_ball_self ht)
  let x := ((0 : Fin 2 → ℂ),S.G 0)
  have hx : ‖x‖=‖S.G 0‖ := by simp [x,Prod.norm_def]
  obtain ⟨hA,hB,_⟩ := S.hard_estimates hR ht hM
  have h := chart_tensor_variation hb hA hB (x := 0) (y := x) (by simp; positivity) (hx ▸ h₀.trans hsep) k hk
  rw [sub_zero,hx] at h
  exact h.trans ((mul_le_mul_of_nonneg_left h₀ (by positivity)).trans_eq (by ring))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
