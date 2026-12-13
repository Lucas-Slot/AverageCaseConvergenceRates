import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealWellBinTruncation
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.CutoffPolynomialBounds

/-! A logarithmic amplitude for both local real-well certificates. Its choice
depends only on the shell truncation order, before either the width or the
fine restart length is chosen. -/

noncomputable section

open Real
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem restarted_real_factor_amplitude (h : ℕ) {b K k : ℝ} (hb : 0 ≤ b) (hK : 0 ≤ K) (hk : 0 < k)
    {T Y : ℕ → ℝ} (hT₀ : ∀ n, 0 ≤ T n) (hY₀ : ∀ n, 0 ≤ Y n)
    (hT : CutoffPolynomialBound id T) (hY : CutoffPolynomialBound id Y) :
    ∃ logAmp : ℕ → ℝ, (∀ n, 0 ≤ logAmp n) ∧ CutoffPolynomialBound id logAmp ∧
      ∀ {r s : ℝ}, 0 < r → k*r ≤ s →
      let n := quarticShellTruncation h r
      max (max (T n*(384*9^(n+4))) (1296*((K+1)*(b/s)^4))) (Y n) ≤ exp (2*logAmp n) := by
  let c := -log (3/4 : ℝ)
  let a := 1296*((K+1)*(b/k)^4)
  have hc : 0 < c := neg_pos.mpr (log_neg (by norm_num) (by norm_num))
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  let logAmp (n : ℕ) := 384*T n+(18+4*c)*(n+2 : ℝ)+a+Y n
  have h₀ (n : ℕ) : 0 ≤ logAmp n := by dsimp only [logAmp]; positivity [hT₀ n,hY₀ n]
  refine ⟨logAmp,h₀,?_,?_⟩
  · exact ((((CutoffPolynomialBound.const _ 384).mul hT).add
      ((CutoffPolynomialBound.const _ (18+4*c)).mul (CutoffPolynomialBound.degree id))).add
      (CutoffPolynomialBound.const _ a)).add hY
  intro r s hr hs n
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hn' : 0 ≤ (n+2 : ℝ) := by positivity
  have hcn := mul_nonneg hc.le hn'
  have hex (x : ℝ) : x ≤ exp x := by linarith only [add_one_le_exp x]
  have hM : logAmp n ≤ 2*logAmp n := by linarith only [h₀ n]
  apply le_trans _ (exp_le_exp.mpr hM)
  apply max_le (max_le ?_ ?_) ?_
  · have h₁ : (9:ℝ)^(n+4) ≤ exp (((n+4 : ℕ):ℝ)*9) := by
      rw [exp_nat_mul]; exact pow_le_pow_left₀ (by norm_num) (hex 9) _
    calc
      T n*(384*9^(n+4)) = (384*T n)*9^(n+4) := by ring
      _ ≤ exp (384*T n)*exp (((n+4 : ℕ):ℝ)*9) := mul_le_mul (hex _) h₁ (by positivity) (exp_pos _).le
      _ ≤ exp (logAmp n) := by
        rw [← exp_add]
        apply exp_le_exp.mpr
        push_cast
        dsimp only [logAmp]
        nlinarith only [hn,hcn,ha,hY₀ n]
  · have hceil : ((34+5*h : ℕ):ℝ)*|log r|/c ≤ n := Nat.le_ceil _
    have hmult : 1 ≤ ((34+5*h : ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ 34+5*h)
    have hlog : -log r ≤ c*(n+2 : ℝ) := calc
      _ ≤ |log r| := neg_le_abs _
      _ ≤ ((34+5*h : ℕ):ℝ)*|log r| := le_mul_of_one_le_left (abs_nonneg _) hmult
      _ ≤ (n:ℝ)*c := (div_le_iff₀ hc).mp hceil
      _ ≤ _ := by linarith only [hc]
    have hrinv : r⁻¹ ≤ exp (c*(n+2 : ℝ)) := by
      simpa only [exp_neg,exp_log hr] using exp_le_exp.mpr hlog
    have hside : b/s ≤ (b/k)*exp (c*(n+2 : ℝ)) := calc
      _ ≤ b/(k*r) := div_le_div_of_nonneg_left hb (mul_pos hk hr) hs
      _ = (b/k)*r⁻¹ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hrinv (div_nonneg hb hk.le)
    have hh := pow_le_pow_left₀ (div_nonneg hb ((mul_pos hk hr).le.trans hs)) hside 4
    calc
      1296*((K+1)*(b/s)^4) ≤ 1296*((K+1)*((b/k)*exp (c*(n+2 : ℝ)))^4) := by gcongr
      _ = a*(exp (c*(n+2 : ℝ)))^4 := by dsimp only [a]; ring
      _ ≤ exp a*exp ((4 : ℕ)*(c*(n+2 : ℝ))) := by
        rw [exp_nat_mul]; exact mul_le_mul_of_nonneg_right (hex _) (pow_nonneg (exp_pos _).le 4)
      _ ≤ exp (logAmp n) := by
        rw [← exp_add]
        apply exp_le_exp.mpr
        dsimp only [logAmp]
        push_cast
        nlinarith only [hT₀ n,hY₀ n,hn]
  · exact (hex _).trans (exp_le_exp.mpr (by dsimp only [logAmp]; nlinarith only [hT₀ n,hn,hcn,ha]))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
