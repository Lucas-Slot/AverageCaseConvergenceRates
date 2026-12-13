import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.QuarticTaylorError
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.GrowthQuartics
import OptimalConvergenceRates.AverageCase.Kostlan.AffineJetChange

/-! The actual fourth Taylor polynomial at a translated center, in units of
the target radius and its fourth power. Its real lower envelope is global
and the holomorphic remainder vanishes to fifth order. -/

noncomputable section
open Set Metric Complex MvPolynomial Finset
open scoped ComplexOrder
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def targetQuartic {n : ℕ} (a : Fin n → ℝ) (r : ℝ) (Q : MvPolynomial (Fin n) ℝ) :=
  C ((r^4)⁻¹) * aeval (fun i ↦ C r*(X i-C (a i))) Q

theorem targetQuartic_degree {n : ℕ} (a : Fin n → ℝ) (r : ℝ) (Q : MvPolynomial (Fin n) ℝ) :
    (targetQuartic a r Q).totalDegree ≤ Q.totalDegree := by
  refine (totalDegree_mul ..).trans ?_
  rw [totalDegree_C,zero_add]
  apply ScaledRobinson.totalDegree_aeval_le_of_linear
  intro i
  apply (totalDegree_mul ..).trans
  rw [totalDegree_C,zero_add]
  exact (totalDegree_sub ..).trans (by simp)

theorem targetQuartic_complex {n : ℕ} (a : Fin n → ℝ) (r : ℝ) (Q : MvPolynomial (Fin n) ℝ) (z : Fin n → ℂ) :
    complexPolynomialValue (targetQuartic a r Q) z =
      ((r : ℂ)^4)⁻¹ * complexPolynomialValue Q ((r : ℂ) • (z-realSlice a)) := by
  let V (i : Fin n) : MvPolynomial (Fin n) ℝ := C r*(X i-C (a i))
  have HE : complexPolynomialValue (aeval V Q) z=complexPolynomialValue Q ((r : ℂ) • (z-realSlice a)) := by
    induction Q using MvPolynomial.induction_on with
    | C k => simp [complexPolynomialValue]
    | add Q Q' h h' => simpa [complexPolynomialValue,map_add] using congrArg₂ (·+·) h h'
    | mul_X Q i h =>
      change (eval₂Hom ofRealHom z) (aeval V (Q*X i))=_
      simp only [map_mul,aeval_X]
      rw [show (eval₂Hom ofRealHom z) (aeval V Q)=_ from h]
      simp [V,complexPolynomialValue,realSlice,smul_eq_mul]
  change (eval₂Hom ofRealHom z) (C (r^4)⁻¹*aeval V Q)=_
  rw [map_mul,eval₂Hom_C,show (eval₂Hom ofRealHom z) (aeval V Q)=_ from HE]
  simp

theorem targetQuartic_real {n : ℕ} (a : Fin n → ℝ) (r : ℝ) (Q : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    eval x (targetQuartic a r Q)=(r^4)⁻¹*eval (r • (x-a)) Q := by
  have he : (r : ℂ) • (realSlice x-realSlice a)=realSlice (r • (x-a)) := by ext i; simp [realSlice,smul_eq_mul]
  have H := targetQuartic_complex a r Q (realSlice x)
  rw [he,complexPolynomialValue_real,complexPolynomialValue_real] at H
  exact_mod_cast H

theorem norm_sub_sq_le_distance (a x : Fin 2 → ℝ) : ‖x-a‖^2 ≤ squaredDistance a x := by
  have hu := squaredDistance_nonneg a x
  have h (i : Fin 2) : (x i-a i)^2 ≤ squaredDistance a x := by
    fin_cases i
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  have hh : ‖x-a‖ ≤ Real.sqrt (squaredDistance a x) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    rw [Pi.sub_apply,Real.norm_eq_abs]
    exact (Real.le_sqrt (abs_nonneg _) hu).mpr (by simpa only [sq_abs] using h i)
  simpa only [Real.sq_sqrt hu] using pow_le_pow_left₀ (norm_nonneg _) hh 2

theorem centered_growth_quartic {f : (Fin 2 → ℂ) → ℂ} {M F r : ℝ} (hM : 0 ≤ M) (hF : 0 ≤ F)
    (hr : 0 < r) (hr' : r ≤ 1/4) (hf : AnalyticOnNhd ℂ f (closedBall 0 1))
    (hb : ∀ z ∈ closedBall 0 1, ‖f z‖ ≤ M^2)
    (hn : ∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1 → 0 ≤ f (realSlice x))
    (hval : ∀ x : Fin 2 → ℝ, ‖x‖ ≤ r → (f (realSlice x)).re ≤ F^2*r^4) (a : Fin 2 → ℝ) :
    let K := 81*(2*M^2+2*(16*M)*(2*F+16*M))
    ∃ Q : MvPolynomial (Fin 2) ℝ, Q.totalDegree ≤ 4 ∧
      (∀ x, -(K*r*(1+squaredDistance a x)^2) ≤ eval x Q) ∧
      ∀ z : Fin 2 → ℂ, r*‖z-realSlice a‖ ≤ 1/8 →
        ‖((r : ℂ)^4)⁻¹*f ((r : ℂ) • (z-realSlice a))-complexPolynomialValue Q z‖ ≤
          333824*M^2*r*‖z-realSlice a‖^5 := by
  intro K
  obtain ⟨p,hp⟩ := hf 0 (mem_closedBall_self zero_le_one)
  let q := realTaylor p 4
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have he := real_quartic_approximation hp hf hb hr.le (hr'.trans (by norm_num))
  refine ⟨targetQuartic a r q,(targetQuartic_degree ..).trans (realTaylor_degree ..),?_,?_⟩
  · intro x
    have H := planar_quartic_lower hM hF (by positivity) hr hr' q (realTaylor_degree ..) hf hb hn hval he (r • (x-a))
    rw [norm_smul,Real.norm_of_nonneg hr.le,mul_pow] at H
    rw [targetQuartic_real,← div_eq_inv_mul,le_div_iff₀ (pow_pos hr _)]
    have hsq := pow_le_pow_left₀ (sq_nonneg _) (norm_sub_sq_le_distance a x) 2
    have ht : 1+‖x-a‖^4 ≤ (1+squaredDistance a x)^2 := by nlinarith only [hsq,squaredDistance_nonneg a x]
    have hmul := mul_le_mul_of_nonneg_left ht (mul_nonneg (mul_nonneg hK hr.le) (pow_nonneg hr.le 4))
    change -(K*r*(r^4+r^4*‖x-a‖^4)) ≤ _ at H
    nlinarith only [H,hmul]
  · intro z hz
    let u := z-realSlice a
    have hu : ‖(r : ℂ) • u‖=r*‖u‖ := by rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hr.le]
    have h := complex_quartic_approximation hp hf hb (fun x hx ↦ (Complex.nonneg_iff.mp (hn x hx)).2.symm)
      ((r : ℂ) • u) (hu.le.trans hz)
    rw [targetQuartic_complex,← mul_sub,norm_mul,norm_inv,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr.le]
    rw [hu] at h
    apply (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (pow_nonneg hr.le _))).trans_eq
    change (r^4)⁻¹*(333824*M^2*(r*‖u‖)^5)=333824*M^2*r*‖u‖^5
    field_simp

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
