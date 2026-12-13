import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.InteriorGrowthTest
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.DistantGrowthCertificate

/-! A growth minimum outside the inner disk gives a strictly positive
unit on the output disk. All Taylor estimates here are at the origin. -/

noncomputable section
open Set Metric Complex MvPolynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem distant_growth_test {f : (Fin 2 → ℂ) → ℂ} (p : MvPolynomial (Fin 2) ℝ)
    (hp : p.totalDegree ≤ 4) (a : Fin 2 → ℝ) {κ ε K L T R F : ℝ}
    (hκ : 0 < κ) (hε : 0 ≤ ε) (hK : 0 ≤ K) (hL : 1 ≤ L) (hT : 0 ≤ T) (hF : 0 ≤ F)
    (hsqrt : Real.sqrt L < R) (hwidth : 2*T < R) (hfar : Real.sqrt L+2 ≤ ‖a‖)
    (hg : ∀ x, -(ε*(1+squaredDistance 0 x)^2) ≤ eval x p)
    (hgrowth : ∀ x, squaredDistance 0 x ≤ L → κ*squaredDistance a x ≤ (f (realSlice x)).re)
    (hval : ∀ x : Fin 2 → ℝ, ‖x‖ ≤ 2*T → (f (realSlice x)).re ≤ F)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 T))
    (hr : ∀ x : Fin 2 → ℝ, ‖x‖ ≤ T → (f (realSlice x)).im=0)
    (herr : ∀ z, ‖z‖ < R → ‖f z-complexPolynomialValue p z‖ ≤ K*‖z‖^5)
    (hsmall : K*R^5 ≤ κ) (hs : K*T^5+(4*ε+κ/L^2)*(2*T^2)^2 ≤ κ/2) :
    let N := 1+F+K*R^5+(4*ε+κ/L^2)*(2*R^2)^2
    ∃ m ≤ 7, LocalSquareFactors f T 0 (max ((9*N)^2) (2*κ)) m := by
  intro N
  have hR : 0 < R := (Real.sqrt_nonneg _).trans_lt hsqrt
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hcurv : 0 ≤ 4*ε+κ/L^2 := by positivity
  have hN : 1 ≤ N := by
    dsimp [N]
    linarith only [hF,mul_nonneg hK (pow_nonneg hR.le 5),mul_nonneg hcurv (sq_nonneg (2*R^2))]
  have hdist (x : Fin 2 → ℝ) : ‖x‖^2 ≤ squaredDistance 0 x ∧ squaredDistance 0 x ≤ 2*‖x‖^2 := by
    simpa only [sub_zero] using And.intro (norm_sub_sq_le_distance 0 x) (squaredDistance_le_norm 0 x)
  have he (x : Fin 2 → ℝ) (hx : ‖x‖ < R) : |(f (realSlice x)).re-eval x p| ≤ K*R^5 := by
    have H := (abs_re_le_norm _).trans (herr (realSlice x) (by rwa [norm_realSlice_eq]))
    rw [complexPolynomialValue_real,Complex.sub_re,Complex.ofReal_re,norm_realSlice_eq] at H
    exact H.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx.le 5) hK)
  refine distant_growth_certificate hp hκ hε hL hT (zero_le_one.trans hN) hg ?_ ?_ hf hr ?_ hs
  · intro x hx
    have hv : ‖x‖ ≤ Real.sqrt L := (Real.le_sqrt (norm_nonneg _) hL₀.le).mpr ((hdist x).1.trans hx)
    have hxa := norm_sub_norm_le a x
    rw [norm_sub_rev a x] at hxa
    have hu : 2 ≤ ‖x-a‖ := by linarith only [hv,hfar,hxa]
    have hdu := (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hu 2).trans (norm_sub_sq_le_distance a x)
    have H := mul_le_mul_of_nonneg_left hdu hκ.le
    linarith only [H,hgrowth x hx,(abs_le.mp (he x (hv.trans_lt hsqrt))).2,hsmall,hκ]
  · intro x hx
    have hx' := hx.trans_lt hwidth
    have hd := (hdist x).2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hx'.le 2) (by norm_num))
    have hb := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (squaredDistance_nonneg ..) hd 2) hcurv
    simp only [distantGrowthQuartic,map_add,map_sub,map_mul,map_pow,eval_C,eval_squaredDistance]
    apply le_trans (b := N)
    · dsimp [N]
      linarith only [(abs_le.mp (he x hx')).1,hval x hx,hb,hκ]
    · simpa only [sq] using le_mul_of_one_le_right (zero_le_one.trans hN) hN
  · intro z hz
    have hv := mem_closedBall_zero_iff.mp hz
    exact (herr z (by linarith only [hv,hwidth,hT])).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 5) hK)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
