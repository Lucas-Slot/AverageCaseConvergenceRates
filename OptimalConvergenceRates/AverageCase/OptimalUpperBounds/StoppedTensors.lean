import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealSliceDerivatives
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ReductionPath

/-! A stopped directional jet bounds the full real derivative tensors. The
same estimate applies at protected points of the preceding split. -/

noncomputable section

open Set Metric Complex
open scoped ComplexOrder
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem protected_real_tensors {n k : ℕ} (hk : k ≤ 3) {f : (Fin n → ℂ) → ℂ} {s b M : ℝ}
    (hs : 0 < s) (hb : 0 < b) (hf : AnalyticOnNhd ℂ f (ball 0 (b*s)))
    (hM : ∀ z ∈ ball 0 (b*s), ‖f z‖ ≤ M*s^4) {x : Fin n → ℝ} (hx : ‖x‖ ≤ b*s/2)
    (v : Fin k → Fin n → ℝ) (hv : ∀ i, ‖v i‖ ≤ 1) :
    |iteratedFDeriv ℝ k (fun y ↦ (f (realSlice y)).re) x v| ≤ (16/b)^k*M*s^(4-k) := by
  let δ := b*s/8
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hk' : (k : ℝ) ≤ 3 := by exact_mod_cast hk
  have hx' : ‖x‖ < b*s-(k:ℝ)*δ := by
    have H := mul_le_mul_of_nonneg_right hk' hδ.le
    dsimp [δ] at H ⊢
    nlinarith [mul_pos hb hs]
  apply (realSlice_tensor_bound hδ hf hM hx' v hv).trans_eq
  dsimp [δ]
  interval_cases k <;> norm_num <;> field_simp [hs.ne',hb.ne'] <;> ring

theorem stopped_real_tensors {n k : ℕ} (hk : k ≤ 3) (P : StoppingInput n) {A : ℝ} (hA : 1 ≤ A)
    (hstop : HasStoppedJets P A) {x : Fin n → ℝ} (hx : ‖x‖ ≤ P.r/8)
    (v : Fin k → Fin n → ℝ) (hv : ∀ i, ‖v i‖ ≤ 1) :
    let M := 81*(4*A^4+2*P.K)+164*P.K
    |iteratedFDeriv ℝ k (fun y ↦ (P.f (realSlice y)).re) x v| ≤ 64^k*M*P.r^(4-k) := by
  intro M
  obtain ⟨p,hp,hj⟩ := hstop
  have hsub : ball (0 : Fin n → ℂ) ((1/4:ℝ)*P.r) ⊆ closedBall 0 P.L :=
    (ball_subset_ball (by linarith [P.threshold_le,P.threshold_pos])).trans ball_subset_closedBall
  have hb (z) (hz : z ∈ ball 0 ((1/4:ℝ)*P.r)) : ‖P.f z‖ ≤ M*P.r^4 := by
    apply complex_stopping_amplitude P.radius_pos P.bound_nonneg hA P.threshold_pos P.threshold_le hp
      P.family.analytic P.family.bound (fun y hy ↦ (Complex.nonneg_iff.mp (P.family.nonnegative y hy)).2.symm)
      hj z
    linarith [mem_ball_zero_iff.mp hz]
  have H := protected_real_tensors hk P.threshold_pos (by norm_num : (0:ℝ) < 1/4)
    (fun z hz ↦ P.family.analytic z (hsub hz)) hb (x := x) (by linarith) v hv
  norm_num at H
  exact H

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
