import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.LinkRealTensors
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StoppedTensors

/-! A child witness lifts to a point on the protected part of the parent
chart. Every parent tensor there has its true preceding-scale bound. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def ReductionLink.liftPoint {n : ℕ} {P : StoppingInput (n+1)} {T : StoppingInput n}
    (l : ReductionLink P T) (x : Fin n → ℝ) :=
  realSplitChart l.rotation (stationaryEmbedding (linkGraph l) x)

theorem ReductionLink.liftPoint_bounds {n : ℕ} {P : StoppingInput (n+1)} {T : StoppingInput n}
    (l : ReductionLink P T) {c B : ℝ} (hl : l.controlled c B) (hc : 0 < c)
    {x : Fin n → ℝ} (hx : ‖x‖ ≤ (T.L:ℝ)) :
    ‖l.liftPoint x‖ ≤ l.S/8 ∧ ‖l.liftPoint x‖ ≤ (P.L:ℝ)/2 := by
  have hS := P.threshold_pos.trans_le l.threshold_le
  have hρ := hc.trans_le hl.1
  rw [l.child_radius] at hx
  have hx' : ‖x‖ < l.S*l.ρ := hx.trans_lt (mul_lt_mul_of_pos_left (by linarith) hS)
  have ht := (linkGraph_control l hl hc hx').2.1
  have h₁ : ‖(linkGraph l x,x)‖ ≤ l.S := max_le
    (ht.trans (mul_le_of_le_one_right hS.le (by linarith [l.outer_le])))
    (hx.trans (mul_le_of_le_one_right hS.le (by linarith [l.inner_le,l.outer_le])))
  have hh : ‖l.liftPoint x‖ ≤ l.S/8 := (realSplitChart_norm _ _).trans (div_le_div_of_nonneg_right h₁ (by norm_num))
  exact ⟨hh,hh.trans (by linarith [l.scale_le,P.L.coe_nonneg])⟩

theorem ReductionLink.protected_tensors {n k : ℕ} {P : StoppingInput (n+1)} {T : StoppingInput n}
    (l : ReductionLink P T) (hk : k ≤ 3) {x : Fin (n+1) → ℝ} (hx : ‖x‖ ≤ l.S/8)
    (v : Fin k → Fin (n+1) → ℝ) (hv : ∀ i, ‖v i‖ ≤ 1) :
    |iteratedFDeriv ℝ k (realChartValue P.f) x v| ≤ 64^k*l.M*l.S^(4-k) := by
  have hS := P.threshold_pos.trans_le l.threshold_le
  have hsub : ball (0 : Fin (n+1) → ℂ) ((1/4:ℝ)*l.S) ⊆ closedBall 0 P.L :=
    (ball_subset_ball (by linarith [l.scale_le,P.L.coe_nonneg])).trans ball_subset_closedBall
  have hb (z : Fin (n+1) → ℂ) (hz : z ∈ ball 0 ((1/4:ℝ)*l.S)) : ‖P.f z‖ ≤ l.M*l.S^4 := by
    let w := ((l.S⁻¹:ℝ):ℂ) • z
    have hw : w ∈ closedBall 0 (1/4:ℝ) := by
      rw [mem_closedBall_zero_iff,show ‖w‖ = _ from norm_smul _ _,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hS.le)]
      calc _ ≤ l.S⁻¹*((1/4)*l.S) := mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hz).le (inv_nonneg.mpr hS.le)
           _ = _ := by field_simp
    have H := l.reduction.normalized_bound w hw
    have he : (l.S:ℂ) • w = z := by simp [w,smul_smul,hS.ne']
    rw [normalizedResidual,he,norm_smul,Real.norm_of_nonneg (by positivity), inv_mul_eq_div] at H
    exact (div_le_iff₀ (pow_pos hS 4)).mp H
  have h := protected_real_tensors hk hS (by norm_num : (0:ℝ) < 1/4)
    (fun z hz ↦ P.family.analytic z (hsub hz)) hb (x := x) (by linarith) v hv
  norm_num at h
  exact h

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
