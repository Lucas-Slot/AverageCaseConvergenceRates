import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.DiskSpectralFactor

/-! Exact two-square certificates for nonnegative one-variable analytic residuals. -/

noncomputable section

open Set Metric Complex
open scoped ComplexConjugate ComplexOrder
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- Two analytic, real-on-real factors on the full open disk. Each has squared
amplitude at most the original uniform bound. -/
theorem analytic_disk_two_squares {f : ℂ → ℂ} {R M : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 R)) (hn : NonnegativeDiameter f R)
    (hb : ∀ z ∈ closedBall 0 R, ‖f z‖ ≤ M) :
    ∃ p q : ℂ → ℂ, AnalyticOnNhd ℂ p (ball 0 R) ∧ AnalyticOnNhd ℂ q (ball 0 R) ∧
      (∀ z ∈ ball 0 R, ‖p z‖ ^ 2 ≤ M ∧ ‖q z‖ ^ 2 ≤ M) ∧
      ∀ x : ℝ, (x : ℂ) ∈ ball 0 R →
        (p x).im = 0 ∧ (q x).im = 0 ∧ p x ^ 2 + q x ^ 2 = f x := by
  obtain ⟨H, hH, hB, hreal⟩ := disk_spectral_factor hR hf hn hb
  let p (z : ℂ) := (H z + diskReflect H z) / 2
  let q (z : ℂ) := (H z - diskReflect H z) / (2 * I)
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb 0 (ball_subset_closedBall (mem_ball_self hR)))
  have hb' (z) (hz : z ∈ ball 0 R) : ‖H z‖ ≤ Real.sqrt M :=
    (Real.le_sqrt (norm_nonneg _) hM).mpr (hB z hz)
  have hRfl := diskReflect_analytic hH
  refine ⟨p, q, fun z hz ↦ ((hH z hz).add (hRfl z hz)).div_const,
    fun z hz ↦ ((hH z hz).sub (hRfl z hz)).div_const, ?_, ?_⟩
  · intro z hz
    have hc : conj z ∈ ball 0 R := by simpa [mem_ball_zero_iff] using hz
    have hn' : ‖diskReflect H z‖ ≤ Real.sqrt M := by simpa [diskReflect] using hb' _ hc
    have hadd := (norm_add_le (H z) (diskReflect H z)).trans (add_le_add (hb' z hz) hn')
    have hsub := (norm_sub_le (H z) (diskReflect H z)).trans (add_le_add (hb' z hz) hn')
    have HP : ‖p z‖ ≤ Real.sqrt M := by
      change ‖(H z + diskReflect H z) / 2‖ ≤ _
      rw [norm_div]
      norm_num
      linarith
    have HQ : ‖q z‖ ≤ Real.sqrt M := by
      change ‖(H z - diskReflect H z) / (2 * I)‖ ≤ _
      rw [norm_div, norm_mul, norm_I, mul_one]
      norm_num
      linarith
    exact ⟨((Real.le_sqrt (norm_nonneg _) hM).mp HP), ((Real.le_sqrt (norm_nonneg _) hM).mp HQ)⟩
  · intro x hx
    have hp : p x = ((H x).re : ℂ) := by simp [p, diskReflect, ← Complex.re_eq_add_conj]
    have hq : q x = ((H x).im : ℂ) := by simp [q, diskReflect, ← Complex.im_eq_sub_conj]
    rw [hp, hq]
    refine ⟨rfl, rfl, ?_⟩
    have hs : (H x).re ^ 2 + (H x).im ^ 2 = ‖f x‖ := by
      rw [← hreal x hx]
      linarith [Complex.sq_norm_sub_sq_re (H x)]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, hs]
    exact RCLike.norm_of_nonneg' (hn x hx)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
