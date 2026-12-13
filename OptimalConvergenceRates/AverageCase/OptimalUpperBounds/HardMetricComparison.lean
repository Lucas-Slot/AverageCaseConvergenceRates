import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StationaryFiberTaylor
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.LocalSquareFactors

/-! Any two normalizations of the same sampled hard Hessian are
uniformly equivalent. The bound is independent of its physical
eigenvalues, including the smallest middle-axis curvature. -/

noncomputable section
open Set Metric Complex Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem hard_metric_bounds {n : ℕ} (H : ComplexHessian n) (hH : ‖H-diagonalHessian n 2‖ ≤ 1)
    (v : Fin n → ℝ) :
    ‖v‖^2 ≤ (H (realSlice v) (realSlice v)).re ∧
      (H (realSlice v) (realSlice v)).re ≤ (2*(n : ℝ)+1)*‖v‖^2 := by
  let S := ∑ i, (v i)^2
  have hS : 0 ≤ S := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hlow : ‖v‖^2 ≤ S := by
    have hh : ‖v‖ ≤ Real.sqrt S := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦
      Real.le_sqrt_of_sq_le (by rw [Real.norm_eq_abs,sq_abs]; exact single_le_sum (fun j _ ↦ sq_nonneg (v j)) (mem_univ i))
    simpa [Real.sq_sqrt hS] using pow_le_pow_left₀ (norm_nonneg _) hh 2
  have hupp : S ≤ (n : ℝ)*‖v‖^2 := by
    calc S ≤ ∑ _i : Fin n, ‖v‖^2 := sum_le_sum fun i _ ↦ by
           simpa [Real.norm_eq_abs,sq_abs] using pow_le_pow_left₀ (norm_nonneg (v i)) (norm_le_pi_norm v i) 2
         _ = _ := by simp
  let T := H-diagonalHessian n 2
  let z := realSlice v
  have hn : ‖T z z‖ ≤ ‖v‖^2 := by
    apply ((T z).le_opNorm _).trans
    apply (mul_le_mul_of_nonneg_right (T.le_opNorm _) (norm_nonneg _)).trans
    rw [show ‖z‖=‖v‖ from norm_realSlice_eq v]
    calc ‖T‖*‖v‖*‖v‖ ≤ (1*‖v‖)*‖v‖ := by gcongr
         _ = _ := by ring
  have hdiag : (diagonalHessian n 2 z z).re = 2*S := by
    have hh : diagonalHessian n 2 z z = ((2*S : ℝ) : ℂ) := by
      rw [diagonalHessian_apply]
      dsimp only [S]
      rw [mul_sum]
      push_cast
      apply sum_congr rfl
      intro i _
      dsimp [z,realSlice]; ring
    rw [hh,ofReal_re]
  have h := abs_le.mp ((abs_re_le_norm (T z z)).trans hn)
  change -‖v‖^2 ≤ (H z z - diagonalHessian n 2 z z).re ∧ (H z z - diagonalHessian n 2 z z).re ≤ ‖v‖^2 at h
  rw [sub_re,hdiag] at h
  change _ ≤ (H z z).re ∧ (H z z).re ≤ _
  constructor <;> nlinarith only [h.1,h.2,hlow,hupp]

theorem hard_metric_comparison {n : ℕ} (H K : ComplexHessian n)
    (hH : ‖H-diagonalHessian n 2‖ ≤ 1) (hK : ‖K-diagonalHessian n 2‖ ≤ 1)
    {A : ℝ} (hA : 0 ≤ A) (v w : Fin n → ℝ)
    (h : (H (realSlice v) (realSlice v)).re ≤ A * (K (realSlice w) (realSlice w)).re) :
    ‖v‖ ≤ Real.sqrt (A*(2*(n : ℝ)+1)) * ‖w‖ := by
  have hs : 0 ≤ A*(2*(n : ℝ)+1) := by positivity
  have hh := (hard_metric_bounds H hH v).1.trans (h.trans
    (mul_le_mul_of_nonneg_left (hard_metric_bounds K hK w).2 hA))
  have hh' : ‖v‖^2 ≤ (Real.sqrt (A*(2*(n : ℝ)+1))*‖w‖)^2 := by
    rw [mul_pow,Real.sq_sqrt hs,mul_assoc]
    exact hh
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hh'

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
