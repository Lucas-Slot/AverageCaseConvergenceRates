import OptimalConvergenceRates.AverageCase.SharpExponent

/-! Logarithmic resolution and absorption of the truncation and gluing errors. -/

noncomputable section

open Real Filter
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds
open OptimalBounds

def orderLog (s : ℕ) : ℝ := 1 + log ((s:ℝ)+2)

def resolution (P : ℕ) (s : ℕ) : ℝ := (orderLog s)^P / ((s:ℝ)+1)

theorem one_le_orderLog (s : ℕ) : 1 ≤ orderLog s := by
  dsimp [orderLog]
  linarith [log_nonneg (show 1 ≤ (s:ℝ)+2 by linarith [Nat.cast_nonneg (α := ℝ) s])]

theorem resolution_pos (P s : ℕ) : 0 < resolution P s := by
  have := one_le_orderLog s
  dsimp [resolution]; positivity

theorem inverse_order_le_resolution (P s : ℕ) : ((s:ℝ)+1)⁻¹ ≤ resolution P s := by
  rw [inv_eq_one_div, resolution]
  exact div_le_div_of_nonneg_right (one_le_pow₀ (one_le_orderLog _)) (by positivity)

theorem resolution_tendsto_zero (P : ℕ) : Tendsto (resolution P) atTop (𝓝 0) := by
  have ht : Tendsto (fun s : ℕ ↦ (s:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  apply squeeze_zero' (Eventually.of_forall fun s ↦ (resolution_pos P s).le) _
    ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).comp ht)
  filter_upwards [eventual_polylog_le_rpow 1 zero_lt_one P (by norm_num : (0:ℝ) < 1/2)] with s h
  have hx : 0 < (s:ℝ)+1 := by positivity
  change resolution P s ≤ ((s:ℝ)+1)^(-(1/2:ℝ))
  rw [resolution, div_le_iff₀ hx]
  calc _ ≤ ((s:ℝ)+1)^(1/2:ℝ) := by simpa [orderLog] using h
       _ = ((s:ℝ)+1)^(-(1/2:ℝ)) * ((s:ℝ)+1) := by
         conv_rhs => rhs; rw [← Real.rpow_one ((s:ℝ)+1)]
         rw [← Real.rpow_add hx]; norm_num

theorem eventually_abs_log_resolution (P : ℕ) :
    ∀ᶠ s : ℕ in atTop, |log (resolution P s)| ≤ orderLog s := by
  filter_upwards [(resolution_tendsto_zero P).eventually_le_const (by norm_num : (0:ℝ) < 1)] with s h
  have hp := resolution_pos P s
  have hmin := Real.log_le_log (inv_pos.mpr (by positivity)) (inverse_order_le_resolution P s)
  rw [Real.log_inv] at hmin
  rw [abs_of_nonpos (Real.log_nonpos hp.le h)]
  have hs := Real.log_le_log (by positivity : 0 < (s:ℝ)+1) (show (s:ℝ)+1 ≤ s+2 by linarith)
  dsimp [orderLog]
  linarith

/-- After a radius loss of `orderLog^B`, exponential localization beats the squared
factor growth `exp(C*orderLog^J)`, any polynomial prefactor, and 35 extra powers. -/
theorem eventually_gluing_error (B J : ℕ) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (a : ℕ) :
    ∀ᶠ s : ℕ in atTop,
      ((s:ℝ)+1)^a * exp (C*(orderLog s)^J) *
        exp (-c*((s:ℝ)+1)*resolution (B+J+2) s/(orderLog s)^B) ≤ ((s:ℝ)+1)^(-(35:ℤ)) := by
  have hl : Tendsto orderLog atTop atTop := by
    exact tendsto_atTop_add_const_left atTop 1 (tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop))
  filter_upwards [hl.eventually_ge_atTop ((C+(a:ℝ)+35)/c)] with s hs
  let L := orderLog s
  let x := (s:ℝ)+1
  have hL : 1 ≤ L := one_le_orderLog s
  have hLp : 0 < L := by linarith
  have hx : 0 < x := by dsimp [x]; positivity
  have hlog : log x ≤ L := by
    dsimp [L,orderLog,x]
    linarith [log_le_log hx (show (s:ℝ)+1 ≤ s+2 by linarith)]
  have he : -c*x*resolution (B+J+2) s/L^B = -c*L^(J+2) := by
    change -c*x*(L^(B+J+2)/x)/L^B = _
    rw [show B+J+2=B+(J+2) by omega, pow_add]
    field_simp
  have hJ : 1 ≤ L^J := one_le_pow₀ hL
  have hJ1 : L ≤ L^(J+1) := by
    rw [pow_succ]; exact le_mul_of_one_le_left hLp.le hJ
  have hJ2 : L^J ≤ L^(J+1) := by rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hL
  have hmain : C*L^J + ((a:ℝ)+35)*log x ≤ c*L^(J+2) := by
    have hcL : C+(a:ℝ)+35 ≤ c*L := by
      have := (div_le_iff₀ hc).mp hs
      linarith
    have h := mul_le_mul_of_nonneg_right hcL (pow_nonneg hLp.le (J+1))
    rw [show J+2=(J+1)+1 by omega, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left hJ2 hC,
      mul_le_mul_of_nonneg_left (hlog.trans hJ1) (by positivity : 0 ≤ (a:ℝ)+35)]
  change x^a * exp (C*L^J) * exp (-c*x*resolution (B+J+2) s/L^B) ≤ _
  have hna : x^a = exp ((a:ℝ)*log x) := by rw [Real.exp_nat_mul,Real.exp_log hx]
  have h35 : x^(-(35:ℤ)) = exp (((-(35:ℤ)):ℝ)*log x) := by
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos hx, mul_comm]
    norm_num
  change _ ≤ x^(-(35:ℤ))
  rw [he, hna, h35, ← exp_add, ← exp_add, exp_le_exp]
  norm_num at *
  linarith

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
