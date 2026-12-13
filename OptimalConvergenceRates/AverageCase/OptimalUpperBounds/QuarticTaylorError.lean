import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ElementaryShift

/-! A fifth-order complex remainder for the genuine real Taylor quartic.
The estimate is pointwise on the inner disk, including the origin. -/

noncomputable section
open Set Metric Complex MvPolynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem complex_quartic_approximation {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    {p : FormalMultilinearSeries ℂ (Fin n → ℂ) ℂ} (hp : HasFPowerSeriesAt f p 0) {M : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) (hb : ∀ z ∈ closedBall 0 1, ‖f z‖ ≤ M)
    (hr : ∀ x : Fin n → ℝ, ‖x‖ ≤ 1 → (f (realSlice x)).im=0)
    (z : Fin n → ℂ) (hz : ‖z‖ ≤ 1/8) :
    ‖f z-complexPolynomialValue (realTaylor p 4) z‖ ≤ 333824*M*‖z‖^5 := by
  let Q := realTaylor p 4
  have H (r : ℝ) (hr₀ : 0 ≤ r) (hr' : r ≤ 1/2) (x : Fin n → ℝ) (hx : ‖x‖ ≤ r) :
      ‖f (realSlice x)-(eval x Q : ℂ)‖ ≤ 2*M*r^5 := by
    have H' := real_quartic_approximation hp hf hb hr₀ hr' x hx
    have he : (((f (realSlice x)).re : ℝ) : ℂ)=f (realSlice x) := by
      apply Complex.ext
      · rfl
      · simpa only [Complex.ofReal_im] using (hr x (hx.trans (hr'.trans (by norm_num)))).symm
    rw [← he,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
    exact H'
  by_cases h : z=0
  · subst z
    have h₀ := H 0 le_rfl (by norm_num) 0 (by simp)
    have hreal : realSlice (0 : Fin n → ℝ)=0 := by ext i; simp [realSlice]
    have hQ : complexPolynomialValue Q (0 : Fin n → ℂ)=(eval (0 : Fin n → ℝ) Q : ℂ) :=
      hreal ▸ complexPolynomialValue_real Q 0
    rw [hreal] at h₀
    change ‖f 0-complexPolynomialValue Q 0‖ ≤ _
    rw [hQ]
    simpa using h₀
  let r := 4*‖z‖
  have hr₀ : 0 < r := mul_pos (by norm_num) (norm_pos_iff.mpr h)
  have hr' : r ≤ 1/2 := by dsimp [r]; linarith
  have H' := quartic_chart_error f hr₀ hr' (fun y hy ↦ hf y (ball_subset_closedBall hy))
    (fun y hy ↦ hb y (ball_subset_closedBall hy)) Q (realTaylor_degree ..) (H r hr₀.le hr') z
    (by dsimp only [r]; linarith)
  apply H'.trans_eq
  dsimp only [r]; ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
