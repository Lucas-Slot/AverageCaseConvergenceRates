import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StationaryConicTrace
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PositiveTaylorTest

/-! Quadratic Taylor control of the horizontal profile of the stationary conic.
The constant and slope are the real horizontal Wiener coefficients. -/

noncomputable section

open Set Metric Complex Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private theorem wiener_horizontal_series (F : BidiskWiener) {x : ℂ} (hx : ‖x‖ ≤ 1) :
    HasSum (fun n : ℕ ↦ (F (n,0) : ℂ)*x^n) (wienerEval F (x,0)) := by
  let V (i : ℕ × ℕ) := F i • bidiskMonomial i (x,0)
  have hs : Summable V := Summable.of_norm_bounded (coefficient_norm_sum F).summable (fun i ↦ by
    change ‖F i • bidiskMonomial i (x,0)‖ ≤ ‖F i‖
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (bidiskMonomial_bound i (max_le hx (by simp))))
  apply hs.hasSum.prod_fiberwise
  intro n
  have H := hasSum_single (f := fun m : ℕ ↦ V (n,m)) 0 (fun m hm ↦ by simp [V,bidiskMonomial,zero_pow hm])
  simpa [V,bidiskMonomial,Complex.real_smul] using H

/-- A horizontal Taylor truncation in the unit Wiener norm on the half disk. -/
theorem wiener_horizontal_remainder (F : BidiskWiener) {x : ℂ} (hx : ‖x‖ ≤ 1/2) (k : ℕ) :
    ‖wienerEval F (x,0)-∑ n ∈ range k, (F (n,0) : ℂ)*x^n‖ ≤ 2*‖F‖*‖x‖^k := by
  apply geometric_taylor_remainder (wiener_horizontal_series F (hx.trans (by norm_num))) (norm_nonneg _) (norm_nonneg _) hx _ k
  intro n
  rw [norm_mul, norm_pow, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm one_ne_zero F (n,0)) (by positivity)

/-- The normalized horizontal profile admits an explicit real slope and a
quadratic error, uniformly in the compression factor. -/
theorem stationary_horizontal_taylor (P B : BidiskWiener) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ 1) :
    let m := P (0,0)
    let L := ρ*(P (1,0)+B (0,0))
    |L| ≤ ‖P‖+‖B‖ ∧
      ∀ u : ℂ, ‖u‖ ≤ 1/2 → let x := (ρ : ℂ)*u
        ‖(wienerEval P (x,0)+x*wienerEval B (x/4,0))-((m : ℂ)+(L : ℂ)*u)‖ ≤
          2*(‖P‖+‖B‖)*‖u‖^2 := by
  intro m L
  have hp := lp.norm_apply_le_norm one_ne_zero P (1,0)
  have hb := lp.norm_apply_le_norm one_ne_zero B (0,0)
  constructor
  · dsimp [L]
    rw [abs_mul, abs_of_nonneg hρ₀]
    exact (mul_le_of_le_one_left (abs_nonneg _) hρ).trans ((abs_add_le ..).trans (add_le_add hp hb))
  intro u hu x
  have hx : ‖x‖ ≤ ‖u‖ := by
    change ‖(ρ : ℂ)*u‖ ≤ _
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hρ₀]
    exact mul_le_of_le_one_left (norm_nonneg _) hρ
  have hdiv : ‖x/4‖ ≤ ‖x‖ := by rw [norm_div]; norm_num; linarith only [norm_nonneg x]
  have hP := wiener_horizontal_remainder P (hx.trans hu) 2
  have hB := wiener_horizontal_remainder B (hdiv.trans (hx.trans hu)) 1
  simp only [sum_range_succ,sum_range_zero,pow_zero,pow_one,mul_one,zero_add] at hP hB
  have heq : (wienerEval P (x,0)+x*wienerEval B (x/4,0))-((m : ℂ)+(L : ℂ)*u) =
      (wienerEval P (x,0)-((P (0,0) : ℂ)+(P (1,0) : ℂ)*x))+
      x*(wienerEval B (x/4,0)-(B (0,0) : ℂ)) := by dsimp [x,L,m]; push_cast; ring
  rw [heq]
  apply (norm_add_le ..).trans
  rw [norm_mul]
  have h₁ := hP.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) (by positivity))
  have h₂ := mul_le_mul hx (hB.trans (mul_le_mul_of_nonneg_left (hdiv.trans hx) (by positivity)))
    (norm_nonneg _) (norm_nonneg _)
  nlinarith only [h₁,h₂]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
