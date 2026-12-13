import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellLinePair
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellRows

/-! Uniform angular coefficient bounds for the square of two real unit lines,
including coincident lines. -/

noncomputable section

open Complex Polynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private theorem elliptic_real_coeff_bound {q : ℝ[X]} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ z : ℂ, ‖z‖=1 → ‖q.eval₂ ofRealHom z‖ ≤ M) (i : ℕ) : |q.coeff i| ≤ M := by
  have H := circle_coefficient_bound (q.map ofRealHom) hM (fun z hz ↦ by
    simpa only [Polynomial.eval_map] using h z hz) i
  simpa [Real.norm_eq_abs] using H

theorem elliptic_linepair_polynomial_bounds {n m : ℂ} (hn : ‖n‖=1) (hm : ‖m‖=1) :
    let Q := (ellipticNormalLine n*ellipticNormalLine m)^2
    Q.natDegree ≤ 4 ∧ (∀ i, |Q.coeff i| ≤ 16) ∧ (∀ i, |(ellipticAngularDerivative 4 Q).coeff i| ≤ 256) ∧
      ‖circleEval (ellipticAngularDerivative 4 Q)‖=8 := by
  intro Q
  have hline (a : ℂ) : (ellipticNormalLine a).natDegree ≤ 1 :=
    (natDegree_add_le ..).trans (max_le ((natDegree_C_mul_le ..).trans natDegree_X_le) (by simp))
  have hd : Q.natDegree ≤ 4 := (natDegree_pow_le ..).trans (by
    have H : (ellipticNormalLine n*ellipticNormalLine m).natDegree ≤ 2 :=
      natDegree_mul_le.trans (add_le_add (hline n) (hline m))
    omega)
  have ha (a : ℂ) (ha : ‖a‖=1) (z : ℂ) (hz : ‖z‖=1) :
      ‖(ellipticNormalLine a).eval₂ ofRealHom z‖ ≤ 2 := by
    simp only [ellipticNormalLine,eval₂_add,eval₂_mul,eval₂_C,eval₂_X,ofRealHom_eq_coe]
    apply (norm_add_le ..).trans
    rw [norm_mul,hz,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    linarith only [Complex.abs_re_le_norm a,Complex.abs_im_le_norm a,ha]
  have hval (z : ℂ) (hz : ‖z‖=1) : ‖Q.eval₂ ofRealHom z‖ ≤ 16 := by
    simp only [Q,eval₂_pow,eval₂_mul,norm_mul,norm_pow]
    exact (pow_le_pow_left₀ (by positivity) (mul_le_mul (ha n hn z hz) (ha m hm z hz)
      (norm_nonneg _) (by norm_num)) 2).trans (by norm_num)
  have hnorm (a : ℂ) (ha : ‖a‖=1) : ‖((a.re : ℝ):ℂ)‖ ≤ 1 := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,ha] using (Complex.abs_re_le_norm a)
  have hder (a : ℂ) : (ellipticNormalLine a).derivative = C a.re := by simp [ellipticNormalLine]
  have hdval (z : ℂ) (hz : ‖z‖=1) : ‖Q.derivative.eval₂ ofRealHom z‖ ≤ 32 := by
    simp only [Q,derivative_pow,derivative_mul,hder,eval₂_mul,eval₂_add,eval₂_C,eval₂_pow,
      ofRealHom_eq_coe,Nat.reduceSub,pow_one]
    rw [norm_mul,norm_mul,norm_mul]
    have H := norm_add_le (((n.re:ℝ):ℂ)*(ellipticNormalLine m).eval₂ ofRealHom z)
      ((ellipticNormalLine n).eval₂ ofRealHom z*((m.re:ℝ):ℂ))
    simp only [norm_mul] at H
    have Hn := mul_le_mul (hnorm n hn) (ha m hm z hz) (norm_nonneg _) zero_le_one
    have Hm := mul_le_mul (ha n hn z hz) (hnorm m hm) (norm_nonneg _) (by norm_num)
    have H₂ := mul_le_mul (ha n hn z hz) (ha m hm z hz) (norm_nonneg _) (by norm_num)
    norm_num
    nlinarith only [H₂,mul_le_mul H₂ (by linarith only [H,Hn,Hm] : ‖_+_‖ ≤ 4) (norm_nonneg _) (by norm_num)]
  refine ⟨hd,elliptic_real_coeff_bound (by norm_num) hval,elliptic_real_coeff_bound (by norm_num) ?_,?_⟩
  · intro z hz
    simp only [ellipticAngularDerivative,eval₂_mul,eval₂_sub,eval₂_add,eval₂_C,eval₂_one,eval₂_pow,eval₂_X,
      Complex.ofRealHom_eq_coe]
    rw [norm_mul]
    have hsq : ‖1+z^2‖ ≤ 2 := (norm_add_le ..).trans (by rw [norm_one,norm_pow,hz]; norm_num)
    have H := norm_sub_le ((1+z^2)*Q.derivative.eval₂ ofRealHom z) (((4:ℂ)*z)*Q.eval₂ ofRealHom z)
    simp only [norm_mul,Complex.norm_ofNat,hz,mul_one] at H
    norm_num
    nlinarith only [H,mul_le_mul hsq (hdval z hz) (norm_nonneg _) (by norm_num),hval z hz]
  · rw [circleEval_angular,norm_mul,norm_mul,norm_mul,elliptic_line_pair_fourth n m hn hm,Complex.norm_I]
    norm_num

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
