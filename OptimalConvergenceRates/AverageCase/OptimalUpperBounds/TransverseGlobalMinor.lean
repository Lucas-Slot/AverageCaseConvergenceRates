import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TransverseMatrixTest

/-! The determinant test on the full real ordinate axis. Beyond the range
of the analytic Taylor estimate, a fixed polynomial of degree sixteen
absorbs the untested part. -/

noncomputable section

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem transverse_macro_radius {D τ Y L : ℝ} (hD : 0 ≤ D) (hτ : 0 < τ) (hY : 1 ≤ Y)
    (hDτ : 64*D^2*τ ≤ 1) (hYL : τ*Y^8 ≤ 1) (hL : 1/L ≤ D*τ) : Y/L ≤ 1/8 := by
  have hy := zero_lt_one.trans_le hY
  have H := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hY (by decide : 2 ≤ 8)) hτ.le).trans hYL
  have H' := mul_le_mul H hDτ (by positivity : 0 ≤ 64*D^2*τ) zero_le_one
  have hn : 8*D*Y*τ ≤ 1 := by
    apply (sq_le_sq₀ (by positivity) zero_le_one).mp
    nlinarith only [H']
  calc Y/L = Y*(1/L) := by ring
       _ ≤ Y*(D*τ) := mul_le_mul_of_nonneg_left hL hy.le
       _ ≤ _ := by linarith only [hn]

theorem transverse_large_ordinate {B C P margin τ v M Y K A : ℝ} (hτ : 0 < τ) (hv : 0 < v)
    (hvM : v ≤ M) (hP : v ≤ P) (hmargin : 2*margin ≤ P) (hY : 1 ≤ Y)
    (hbig : 1 ≤ τ*Y^8) (hA : 0 ≤ A) (hC : |C| ≤ A*τ^2*Y^6)
    (hB : |B| ≤ (K*Y^4)*τ*Real.sqrt P) :
    -((A+K^2)*M*τ^3*Y^16/v) ≤ C-B^2/(4*(P-margin)) := by
  have hM := hv.le.trans hvM
  have hP₀ := hv.trans_le hP
  have hd : 0 < P-margin := by linarith only [hmargin,hP₀]
  have hy := zero_lt_one.trans_le hY
  have hratio : B^2/(4*(P-margin)) ≤ K^2*τ^2*Y^8 := by
    apply (div_le_iff₀ (by positivity : 0 < 4*(P-margin))).mpr
    have H := pow_le_pow_left₀ (abs_nonneg _) hB 2
    rw [sq_abs,mul_pow,Real.sq_sqrt hP₀.le] at H
    have H' := mul_le_mul_of_nonneg_left (by linarith only [hmargin,hP₀] : P ≤ 4*(P-margin))
      (by positivity : 0 ≤ K^2*τ^2*Y^8)
    nlinarith only [H,H']
  have hC' := (abs_le.mp hC).1
  have hY₆ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hY (by decide : 6 ≤ 8))
    (mul_nonneg hA (sq_nonneg τ))
  have H : -(C-B^2/(4*(P-margin))) ≤ (A+K^2)*τ^2*Y^8 := by linarith only [hratio,hC',hY₆]
  have hpad := mul_le_mul_of_nonneg_left hbig (by positivity : 0 ≤ (A+K^2)*M*τ^2*Y^8)
  apply (neg_le.mpr ((le_div_iff₀ hv).mpr ?_))
  nlinarith only [mul_le_mul H hvM hv.le (by positivity),hpad]

def transverseGlobalMinorCost (M K D G J V A : ℝ) :=
  256*(transverseMinorCost M K D G J V+(A+K^2)*M)

theorem transverse_global_minor {B C P b a v M K D G J V A margin τ y : ℝ}
    (hv : 0 < v) (hvP : v ≤ P) (hvM : v ≤ M) (hτ : 0 < τ) (hτP : τ ≤ P)
    (hK : 0 ≤ K) (hD : 0 ≤ D) (hG : 0 ≤ G) (hJ : 0 ≤ J) (hV : 0 ≤ V) (hA : 0 ≤ A)
    (hmargin : 2*margin ≤ P) (hm : margin ≤ J*τ) (hK₀ : K^2*τ ≤ v) :
    let Y := 1+|y|
    |C| ≤ A*τ^2*Y^6 → |B| ≤ (K*Y^4)*τ*Real.sqrt P → |b| ≤ G*Real.sqrt P → |a| ≤ D →
    (τ*Y^8 ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → 0 ≤ C+x*B+x^2*(P+b*x+a*x^2)+
      9*D*τ*Y^4*x^2+D*τ^2*Y^5*|x|+V*Y^7*τ^3) →
    -(transverseGlobalMinorCost M K D G J V A*τ^3/v)*(1+y^2)^8 ≤ C-B^2/(4*(P-margin)) := by
  intro Y hC hB hb ha hn
  have hM := hv.le.trans hvM
  have hY : 1 ≤ Y := le_add_of_nonneg_right (abs_nonneg _)
  let N := transverseMinorCost M K D G J V
  let A' := (A+K^2)*M
  have hN : 0 ≤ N := by dsimp only [N,transverseMinorCost]; positivity
  have hA' : 0 ≤ A' := by dsimp only [A']; positivity
  have H : -((N+A')*τ^3*Y^16/v) ≤ C-B^2/(4*(P-margin)) := by
    have mono {n : ℝ} (h : n ≤ N+A') : -((N+A')*τ^3*Y^16/v) ≤ -(n*τ^3*Y^16/v) := by gcongr
    by_cases hsmall : τ*Y^8 ≤ 1
    · have hp := mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ K^2*τ)
      have htest : ((K*Y^4)*τ)^2 ≤ P := by nlinarith only [hp,hK₀,hvP]
      exact (mono (le_add_of_nonneg_right hA')).trans (transverse_test_minor hv hvP hvM hτ hτP hY
        hK hD hG hJ hV hmargin hm hB hb ha htest (hn hsmall))
    · exact (mono (le_add_of_nonneg_left hN)).trans
        (transverse_large_ordinate hτ hv hvM hvP hmargin hY (le_of_not_ge hsmall) hA hC hB)
  have hy : Y^2 ≤ 2*(1+y^2) := by
    dsimp only [Y]
    nlinarith only [sq_abs y,sq_nonneg (|y|-1)]
  have hw := pow_le_pow_left₀ (sq_nonneg Y) hy 8
  have hw' : Y^16 ≤ 256*(1+y^2)^8 := by norm_num [←pow_mul,mul_pow] at hw; exact hw
  apply le_trans _ H
  have hmul := mul_le_mul_of_nonneg_left hw' (by positivity : 0 ≤ (N+A')*τ^3/v)
  change -(256*(N+A')*τ^3/v)*(1+y^2)^8 ≤ -((N+A')*τ^3*Y^16/v)
  calc _ = -(((N+A')*τ^3/v)*(256*(1+y^2)^8)) := by ring
       _ ≤ -(((N+A')*τ^3/v)*Y^16) := neg_le_neg hmul
       _ = _ := by ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
