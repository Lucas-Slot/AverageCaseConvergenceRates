import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.GrowthTaylorRemainder

/-! Quadratic growth of the actual nonnegative function gives exact
analytic squares at an interior minimum, with a fifth-order Taylor error. -/

noncomputable section
open Set Metric Complex MvPolynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem realSlice_sub_norm (x a : Fin 2 → ℝ) :
    ‖realSlice x-realSlice a‖ = ‖x-a‖ := by
  rw [← norm_realSlice_eq (x-a)]
  congr 1
  ext i
  simp [realSlice]

theorem squaredDistance_le_norm (a x : Fin 2 → ℝ) :
    squaredDistance a x ≤ 2*‖x-a‖^2 := by
  have H (i : Fin 2) : (x i-a i)^2 ≤ ‖x-a‖^2 := by
    simpa only [Pi.sub_apply,Real.norm_eq_abs,sq_abs] using
      pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (x-a) i) 2
  dsimp only [squaredDistance]
  linarith only [H 0,H 1]

theorem growth_error_real {f : (Fin 2 → ℂ) → ℂ} {p : MvPolynomial (Fin 2) ℝ}
    (a x : Fin 2 → ℝ) {K : ℝ}
    (he : ‖f (realSlice x)-complexPolynomialValue p (realSlice x)‖ ≤ K*‖realSlice x-realSlice a‖^5) :
    |(f (realSlice x)).re-eval x p| ≤ K*‖x-a‖^5 := by
  have h := (abs_re_le_norm _).trans he
  simpa only [complexPolynomialValue_real,Complex.sub_re,Complex.ofReal_re,realSlice_sub_norm] using h

theorem interior_growth_test {f : (Fin 2 → ℂ) → ℂ} (p : MvPolynomial (Fin 2) ℝ)
    (hp : p.totalDegree ≤ 4) (a : Fin 2 → ℝ) {κ ε K L T R F : ℝ}
    (hκ : 0 < κ) (hε : 0 ≤ ε) (hK : 0 ≤ K) (hL : 1 ≤ L) (hT : 0 ≤ T) (hF : 0 ≤ F)
    (hsqrt : Real.sqrt L < R) (hwidth : 2*T+‖a‖ < R)
    (hg : ∀ x, -(ε*(1+squaredDistance a x)^2) ≤ eval x p)
    (hgrowth : ∀ x, squaredDistance a x ≤ L → κ*squaredDistance a x ≤ (f (realSlice x)).re)
    (hval : ∀ x : Fin 2 → ℝ, ‖x‖ ≤ 2*T → (f (realSlice x)).re ≤ F)
    (hf : ∀ z, ‖z-realSlice a‖ < R → AnalyticAt ℂ f z)
    (hr : ∀ x : Fin 2 → ℝ, ‖realSlice x-realSlice a‖ < R → (f (realSlice x)).im=0)
    (herr : ∀ z, ‖z-realSlice a‖ < R → ‖f z-complexPolynomialValue p z‖ ≤ K*‖z-realSlice a‖^5)
    (hsmall : K*R^3 ≤ κ/2)
    (hs : 4*(K*R^5)/R^2+(4*ε+κ/L)*(2*(T+‖a‖)^2) ≤ (κ/2)/8) :
    let N := 1+F+K*R^5+(4*ε+κ/L)*(2*R^2)^2
    ∃ m ≤ 8, LocalSquareFactors f T 0 (max ((9*N)^2) (5*(κ/2)*(T+‖a‖)^2)) m := by
  intro N
  have hR : 0 < R := (Real.sqrt_nonneg _).trans_lt hsqrt
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hcurv : 0 ≤ 4*ε+κ/L := by positivity
  have hN : 1 ≤ N := by
    dsimp [N]
    have h := mul_nonneg hK (pow_nonneg hR.le 5)
    linarith only [h,hF,mul_nonneg hcurv (sq_nonneg (2*R^2))]
  obtain ⟨E,HE,e₀,ex,ey,he⟩ := growth_taylor_remainder p a hR hK hf hr herr
  refine interior_growth_certificate hp a hκ hε hL hT (mul_nonneg hK (pow_nonneg hR.le 5))
    (zero_le_one.trans hN) (by linarith only [hwidth,hT]) hg ?_ ?_ E HE e₀ ex ey
    (fun x _ ↦ by simpa only [complexPolynomialValue_real] using he (realSlice x)) hs
  · intro x hx
    have hu := norm_sub_sq_le_distance a x
    have hv : ‖x-a‖ ≤ Real.sqrt L := (Real.le_sqrt (norm_nonneg _) hL₀.le).mpr (hu.trans hx)
    have hv' : ‖realSlice x-realSlice a‖ < R := by rw [realSlice_sub_norm]; exact hv.trans_lt hsqrt
    have H := (abs_le.mp (growth_error_real a x (herr _ hv'))).2
    have hm : K*‖x-a‖^5 ≤ κ/2*squaredDistance a x := by
      calc _ = (K*‖x-a‖^3)*‖x-a‖^2 := by ring
           _ ≤ _ := mul_le_mul ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hv.trans hsqrt.le) 3) hK).trans hsmall)
             hu (sq_nonneg _) (by positivity)
    linarith only [H,hm,hgrowth x hx]
  · intro x hx
    have hxa := (norm_sub_le x a).trans (add_le_add hx (le_refl ‖a‖))
    have hv : ‖x-a‖ ≤ R := (hxa.trans_lt hwidth).le
    have he' := (abs_le.mp (growth_error_real a x (herr _ (by rw [realSlice_sub_norm]; exact hxa.trans_lt hwidth)))).1
    have hkr := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 5) hK
    have hd := (squaredDistance_le_norm a x).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hv 2) (by norm_num))
    have hb := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (squaredDistance_nonneg ..) hd 2) hcurv
    simp only [interiorGrowthQuartic,map_add,map_sub,map_mul,map_pow,eval_C,eval_squaredDistance]
    apply le_trans (b := N)
    · dsimp [N]
      linarith only [he',hkr,hval x hx,hb,mul_nonneg (by positivity : 0 ≤ κ/2) (squaredDistance_nonneg a x)]
    · simpa only [sq] using le_mul_of_one_le_right (zero_le_one.trans hN) hN

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
