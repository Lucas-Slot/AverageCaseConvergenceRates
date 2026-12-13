import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedQuarticCharts

/-! A weak unit direction stays quantitatively transverse to the strong
horizontal axis. This lower bound survives the signed triangular chart. -/

noncomputable section

open Set Metric
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem weak_quartic_transverse (q : Fin 5 → ℝ) (u : Fin 2 → ℝ) {η D : ℝ} (hη : 0 < η) (hD : 0 ≤ D)
    (hu : u 0^2+u 1^2=1) (hq : ‖q‖ ≤ D) (h₀ : η ≤ |q 0|)
    (hweak : |binaryQuarticValue q (u 0) (u 1)| ≤ η/4) :
    min (1/2) (η/(16*(D+1))) ≤ |u 1| := by
  let X := u 0
  let Y := u 1
  have hx : |X| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith only [hu,sq_nonneg (u 1),sq_nonneg (X-1),sq_nonneg (X+1)]
  have hy : |Y| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith only [hu,sq_nonneg (u 0),sq_nonneg (Y-1),sq_nonneg (Y+1)]
  have hb (i : Fin 5) : |q i| ≤ D := (norm_le_pi_norm q i).trans hq
  have ht (i : Fin 5) (k l : ℕ) : |q i*X^k*Y^l| ≤ D := by
    rw [abs_mul,abs_mul,abs_pow,abs_pow]
    exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) hy)).trans
      ((mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hx)).trans (hb i))
  let T := q 1*X^3+q 2*X^2*Y+q 3*X*Y^2+q 4*Y^3
  have hT : |T| ≤ 4*D := by
    have H := (abs_add_le (q 1*X^3+q 2*X^2*Y+q 3*X*Y^2) (q 4*Y^3)).trans
      (add_le_add (abs_add_le ..) le_rfl)
    have H₁ := ht 1 3 0
    have H₂ := ht 2 2 1
    have H₃ := ht 3 1 2
    have H₄ := ht 4 0 3
    simp only [pow_zero,mul_one,pow_one] at H₁ H₂ H₃ H₄
    dsimp only [T]
    linarith only [H,abs_add_le (q 1*X^3) (q 2*X^2*Y),H₁,H₂,H₃,H₄]
  have he : q 0*X^4=binaryQuarticValue q X Y-T*Y := by dsimp [binaryQuarticValue,T]; ring
  have hmain : |q 0| * |X|^4 ≤ η/4+4*D*|Y| := by
    rw [←abs_pow,←abs_mul,he]
    exact (abs_sub ..).trans (add_le_add hweak ((abs_mul ..).le.trans (mul_le_mul_of_nonneg_right hT (abs_nonneg _))))
  by_contra! h
  have hy₀ : |Y| < 1/2 := h.trans_le (min_le_left ..)
  have hy₁ := (lt_div_iff₀ (by positivity : 0 < 16*(D+1))).mp (h.trans_le (min_le_right ..))
  have hs : |Y|^2 ≤ (1/2:ℝ)^2 := pow_le_pow_left₀ (abs_nonneg _) hy₀.le 2
  rw [sq_abs] at hs
  have hx₂ : 3/4 ≤ X^2 := by linarith only [hu,hs]
  have hx₄ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/4) hx₂ 2
  have hhalf : 1/2 ≤ |X|^4 := by rw [←sq_abs X] at hx₄; nlinarith only [hx₄]
  nlinarith only [mul_le_mul h₀ hhalf (by norm_num : (0:ℝ) ≤ 1/2) (abs_nonneg (q 0)),hmain,hy₁,abs_nonneg Y]

theorem signed_weak_direction_norm (q : Fin 5 → ℝ) (u : Fin 2 → ℝ) (j e : ℝ) {η D : ℝ}
    (hη : 0 < η) (hD : 0 ≤ D) (hu : u 0^2+u 1^2=1) (hq : ‖q‖ ≤ D) (h₀ : η ≤ |q 0|)
    (hweak : |binaryQuarticValue q (u 0) (u 1)| ≤ η/4) :
    min (1/2) (η/(16*(D+1))) ≤ ‖(![j*u 0+e*u 1,u 1] : Fin 2 → ℝ)‖ :=
  (weak_quartic_transverse q u hη hD hu hq h₀ hweak).trans
    (norm_le_pi_norm (![j*u 0+e*u 1,u 1] : Fin 2 → ℝ) 1)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
