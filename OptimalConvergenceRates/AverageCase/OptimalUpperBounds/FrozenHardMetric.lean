import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalHardLine

/-! Compare hard coordinate systems chosen from different stopping
witnesses on one fixed Taylor fiber. Both sample the same objective
along a physical hard line, up to their normalization and constant. -/

noncomputable section
open Set Metric Complex
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem frozen_hard_metric {n d k : ℕ} (hd : 1 ≤ 2*d) (p : Fin n → ℝ) (U : ChartFrame n)
    (j : Fin 2 ↪ Fin n) (F G : Form (n+1) (2*d)) (w : Fin n → ℝ) (hw : ∀ i, w (j i) = 0)
    (f g : (Fin 2 → ℂ) × (Fin k → ℂ) → ℂ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    {m m' c c' : ℝ} (hm' : 0 < m') (a b : Fin k → ℝ)
    (hF : ∀ t : ℝ, (f (0,realSlice (t • a))).re = m * (affineProjectiveValue F (p + U (t • w)) - c))
    (hG : ∀ t : ℝ, (g (0,realSlice (t • b))).re = m' * (affineProjectiveValue G (p + U (t • w)) - c')) :
    let S (H : Form (n+1) (2*d)) := splitTiltJet (slopeIndexEquiv hd j) (projectiveTaylorBlock le_rfl p U H)
    (S G).2 = (S F).2 →
    (fiberHessian f 0 (realSlice a) (realSlice a)).re = (m/m') * (fiberHessian g 0 (realSlice b) (realSlice b)).re := by
  intro S hs
  let l (t : ℝ) := (f (0,realSlice (t • a))).re
  let l' (t : ℝ) := (g (0,realSlice (t • b))).re
  have he : l = fun t : ℝ ↦ (m/m') * l' t + m*(c'-c) := by
    funext t
    have H := frozen_hard_values hd p U j F G (t • w) (fun i ↦ by simp [hw]) hs
    dsimp only [l,l']
    rw [hF,hG,H]
    field_simp
    ring
  change _ = _ * (fiberHessian g 0 (realSlice b) (realSlice b)).re
  rw [← physical_hard_line_second hf,← physical_hard_line_second hg]
  change deriv (deriv l) 0 = (m/m') * deriv (deriv l') 0
  rw [he,deriv_add_const',deriv_const_mul_field',deriv_const_mul_field]

theorem frozen_metric_comparison {k : ℕ} {f g : (Fin 2 → ℂ) × (Fin k → ℂ) → ℂ}
    {a b : Fin k → ℝ} {M : ℝ} (hM : 0 ≤ M) (hM' : M ≤ 16)
    (hf : ‖fiberHessian f 0 - diagonalHessian k 2‖ ≤ 1) (hg : ‖fiberHessian g 0 - diagonalHessian k 2‖ ≤ 1)
    (he : (fiberHessian f 0 (realSlice a) (realSlice a)).re = M * (fiberHessian g 0 (realSlice b) (realSlice b)).re) :
    ‖a‖ ≤ Real.sqrt (16*(2*(k : ℝ)+1)) * ‖b‖ := by
  apply (hard_metric_comparison _ _ hf hg hM a b he.le).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hM' (by positivity))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
