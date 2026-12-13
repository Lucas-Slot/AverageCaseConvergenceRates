import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledParabolaOrigin
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HardParabolaComparison

/-! Uniform analytic constants for moving the stationary tangent and bend
to the enlarged flag center. They depend on the analytic radius and bound,
and are independent of the scale of the stopping shell. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem chart_parabola_tensor_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M) :
    ∃ B : ℝ, 0 < B ∧ ∀ (f : E → ℂ), AnalyticOnNhd ℂ f (ball 0 R) →
      (∀ z ∈ ball 0 R, ‖f z‖ ≤ M) → ∀ x : E, ‖x‖ ≤ R/4 →
      let H := fderiv ℂ (fderiv ℂ f)
      let T := fderiv ℂ H
      ‖H 0-H x‖ ≤ B*‖x‖ ∧ ‖T 0-T x‖ ≤ B*‖x‖ ∧ ‖T 0‖ ≤ B ∧
        (∀ k ≤ 5, ‖iteratedFDeriv ℂ k f 0‖ ≤ B) ∧
        ∀ k ≤ 5, ‖iteratedFDeriv ℂ k f x-iteratedFDeriv ℂ k f 0‖ ≤ B*‖x‖ := by
  let d := R/16
  have hd : 0 < d := by dsimp [d]; positivity
  let b := (1+32/R)^5*M
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hb' (k : ℕ) (hk : k ≤ 5) : (32/R)^k*M ≤ b := by
    apply mul_le_mul_of_nonneg_right _ hM
    exact (pow_le_pow_left₀ (by positivity) (by linarith : 32/R ≤ 1+32/R) k).trans
      (pow_le_pow_right₀ (by linarith [show 0 ≤ 32/R by positivity]) hk)
  let c := (2/d)^3*M
  let c' := (2/d)^3*(2*M/d)
  let B := 1+b+(16/R)*b+c+c'
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hc' : 0 ≤ c' := by dsimp [c']; positivity
  have hbr : 0 ≤ (16/R)*b := by positivity
  have hB : 0 < B := by dsimp only [B]; linarith
  refine ⟨B,hB,?_⟩
  intro f ha hm x hx H T
  have hsm : R/4 < R-d-3*d := by dsimp [d]; linarith
  have hx₀ : (0:E) ∈ ball 0 (R-d-3*d) := mem_ball_self (by linarith)
  have hx₁ := mem_ball_zero_iff.mpr (hx.trans_lt hsm)
  have inc : ball (0:E) (R-d-3*d) ⊆ ball 0 (R-3*d) := ball_subset_ball (by linarith)
  have h := (chart_derivative_variation hd ha hm (inc hx₁) (inc hx₀)).2
  rw [zero_sub,norm_neg] at h
  have ha' (z : E) (hz : z ∈ ball 0 (R-d)) := (ha z (ball_subset_ball (by linarith : R-d ≤ R) hz)).fderiv
  have h' := (chart_derivative_variation hd ha'
    (fun z hz ↦ chart_fderiv_bound hd ha hm hz) hx₁ hx₀).2
  rw [zero_sub,norm_neg] at h'
  have hj (k : ℕ) (hk : k ≤ 5) : ‖iteratedFDeriv ℂ k f 0‖ ≤ B := by
    have hk' : (k : ℝ) ≤ 5 := by exact_mod_cast hk
    have H₀ := chart_iteratedFDeriv_bound hd ha hm k (mem_ball_self (x := (0:E)) (by
      dsimp only [d]; nlinarith only [mul_le_mul_of_nonneg_right hk' hR.le,hR] : 0 < R-(k:ℝ)*d))
    rw [show 2/d=32/R by dsimp [d]; ring] at H₀
    exact (H₀.trans (hb' k hk)).trans (by dsimp only [B]; linarith)
  refine ⟨h.trans (mul_le_mul_of_nonneg_right (by change c ≤ B; dsimp only [B]; linarith) (norm_nonneg _)),
    h'.trans (mul_le_mul_of_nonneg_right (by change c' ≤ B; dsimp only [B]; linarith) (norm_nonneg _)),?_,hj,?_⟩
  · have hh := hj 3 (by decide)
    change ‖fderiv ℂ (fderiv ℂ (fderiv ℂ f)) 0‖ ≤ B
    rwa [←norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
  · intro k hk
    have hh := chart_tensor_variation hR ha hm (x := 0) (y := x) (by simp; positivity) hx k hk
    rw [sub_zero] at hh
    apply hh.trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg x)
    calc (16/R)*(32/R)^k*M = (16/R)*((32/R)^k*M) := by ring
         _ ≤ (16/R)*b := mul_le_mul_of_nonneg_left (hb' k hk) (by positivity)
         _ ≤ B := by dsimp only [B]; linarith

theorem central_parabola_axes {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    {B J W : ℝ} (hB : 0 ≤ B) (hJ : 0 ≤ J) (hW : 0 ≤ W) :
    ∃ K L : ℝ, 0 ≤ K ∧ 0 ≤ L ∧ ∀ (f : HardAmbient E n → ℂ)
      (hH : ‖fiberHessian f 0-diagonalHessian n 2‖ ≤ 1) (x ℓ w : HardAmbient E n) {δ : ℝ},
      0 ≤ δ → δ ≤ 1 → ‖x‖ ≤ J*δ → ‖ℓ‖ ≤ W → ‖w‖ ≤ W → w.1=0 →
      let A := hardGradientEval E n
      let H := fderiv ℂ (fderiv ℂ f)
      let T := fderiv ℂ H
      let ℓ₀ := centralHardTangent f hH ℓ.1
      let w₀ := centralHardBend f hH ℓ₀
      A (H x ℓ)=0 → A (T x ℓ ℓ+(2:ℂ) • H x w)=0 →
      ‖H 0-H x‖ ≤ B*‖x‖ → ‖T 0-T x‖ ≤ B*‖x‖ → ‖T 0‖ ≤ B →
      W ≤ K ∧ ‖ℓ₀‖ ≤ K ∧ ‖w₀‖ ≤ K ∧ ‖ℓ-ℓ₀‖ ≤ L*δ ∧ ‖w-w₀‖ ≤ L*δ := by
  let D := B*J*W
  let U := W+D
  let L' := B*(U+W)*D+B*J*W^2+2*B*J*W
  let L := D+L'
  let K := W+L
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hL' : 0 ≤ L' := by dsimp [L']; positivity
  have hL : 0 ≤ L := add_nonneg hD hL'
  refine ⟨K,L,add_nonneg hW hL,hL,?_⟩
  intro f hH x ℓ w δ hδ hδ' hx hℓ hw hw₁ A H T ℓ₀ w₀ hs hs₂ hHx hTx hT
  have hb : ‖H 0-H x‖ ≤ B*J*δ := hHx.trans ((mul_le_mul_of_nonneg_left hx hB).trans_eq (by ring))
  have hc : ‖T 0-T x‖ ≤ B*J*δ := hTx.trans ((mul_le_mul_of_nonneg_left hx hB).trans_eq (by ring))
  have hl : ‖ℓ-ℓ₀‖ ≤ D*δ := (hard_tangent_comparison f hH x ℓ hs).trans
    ((mul_le_mul hb hℓ (norm_nonneg _) (by positivity)).trans_eq (by dsimp [D]; ring))
  have norm_move (a b : HardAmbient E n) : ‖b‖ ≤ ‖a‖+‖a-b‖ := by
    have hh := norm_sub_le a (a-b)
    rwa [sub_sub_cancel] at hh
  have hl₀ : ‖ℓ₀‖ ≤ U := (norm_move ℓ ℓ₀).trans (add_le_add hℓ (hl.trans (mul_le_of_le_one_right hD hδ')))
  have hw' := hard_bend_comparison f hH x ℓ w hw₁ hs₂
  have hw'' : 2*‖w-w₀‖ ≤ L'*δ := by
    apply hw'.trans
    calc _ ≤ B*(U+W)*(D*δ)+(B*J*δ)*W^2+2*(B*J*δ)*W := by gcongr
         _ = _ := by dsimp only [L']; ring
  have hw₀ : ‖w-w₀‖ ≤ L'*δ := by linarith only [hw'',norm_nonneg (w-w₀)]
  have lD : D ≤ L := le_add_of_nonneg_right hL'
  have lL : L' ≤ L := le_add_of_nonneg_left hD
  have hK : W ≤ K := le_add_of_nonneg_right hL
  exact ⟨hK,hl₀.trans (add_le_add le_rfl lD),
    (norm_move w w₀).trans (add_le_add hw ((hw₀.trans (mul_le_of_le_one_right hL' hδ')).trans lL)),
    hl.trans (mul_le_mul_of_nonneg_right lD hδ),hw₀.trans (mul_le_mul_of_nonneg_right lL hδ)⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
