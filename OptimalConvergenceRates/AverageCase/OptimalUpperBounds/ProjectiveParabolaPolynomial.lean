import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ComplexProjectiveBlock

/-! Restricting the original multivariate Taylor polynomial to the lifted
physical parabola. A polynomial which first appears in degree k has the
same coefficient of degree k on the parabola and on its tangent line. -/

noncomputable section

open Finset Complex Polynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def projectiveParabolaPolynomial {n : ℕ} (v w : Fin n → ℂ) : MvPolynomial (Fin n) ℝ →+* ℂ[X] :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp ofRealHom) (fun i ↦ X*(C (v i)+X*C (w i)))

theorem projectiveParabolaPolynomial_eval {n : ℕ} (v w : Fin n → ℂ) (P : MvPolynomial (Fin n) ℝ) (z : ℂ) :
    (projectiveParabolaPolynomial v w P).eval z=evalComplex (z • v+z^2 • w) P := by
  have he : (Polynomial.evalRingHom z).comp (projectiveParabolaPolynomial v w)=evalComplex (z • v+z^2 • w) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [projectiveParabolaPolynomial,evalComplex]
    · intro i; simp [projectiveParabolaPolynomial,evalComplex,smul_eq_mul]; ring
  exact RingHom.congr_fun he P

theorem projectiveParabolaPolynomial_monomial {n : ℕ} (v w : Fin n → ℂ) (e : Fin n →₀ ℕ) (r : ℝ) :
    projectiveParabolaPolynomial v w (MvPolynomial.monomial e r)=
      (C (r:ℂ)*∏ i, (C (v i)+X*C (w i))^(e i))*X^e.degree := by
  simp only [projectiveParabolaPolynomial,MvPolynomial.eval₂Hom_monomial,RingHom.coe_comp,Function.comp_apply]
  rw [Finsupp.prod_fintype]
  · change C (r:ℂ)*_=_
    simp only [mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum,←Finsupp.degree_eq_sum]
    ring
  · intro i; simp

private theorem projective_curve_monomial_leading {n : ℕ} (v w : Fin n → ℂ) (e : Fin n →₀ ℕ) (r : ℝ) :
    (projectiveParabolaPolynomial v w (MvPolynomial.monomial e r)).coeff e.degree=
      (r:ℂ)*∏ i, (v i)^(e i) := by
  rw [projectiveParabolaPolynomial_monomial,coeff_mul_X_pow',if_pos le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero]
  simp only [eval_mul,eval_C,eval_prod,eval_pow,eval_add,eval_X,zero_mul,add_zero]

theorem projective_curve_zero_coeff {n k : ℕ} (v w : Fin n → ℂ) (P : MvPolynomial (Fin n) ℝ)
    (hP : ∀ e : Fin n →₀ ℕ, e.degree ≤ k → P.coeff e=0) :
    (projectiveParabolaPolynomial v w P).coeff k=0 := by
  conv_lhs => rw [P.as_sum,map_sum,finsetSum_coeff]
  apply sum_eq_zero
  intro e he
  have hk : ¬e.degree ≤ k := fun h ↦ (Finsupp.mem_support_iff.mp he) (hP e h)
  rw [projectiveParabolaPolynomial_monomial,coeff_mul_X_pow',if_neg hk]

theorem projective_curve_leading_coeff {n k : ℕ} (v w : Fin n → ℂ) (P : MvPolynomial (Fin n) ℝ)
    (hP : ∀ e : Fin n →₀ ℕ, e.degree < k → P.coeff e=0) :
    (projectiveParabolaPolynomial v w P).coeff k=(projectiveParabolaPolynomial v 0 P).coeff k := by
  conv_lhs => rw [P.as_sum,map_sum,finsetSum_coeff]
  conv_rhs => rw [P.as_sum,map_sum,finsetSum_coeff]
  apply sum_congr rfl
  intro e he
  have hk : k ≤ e.degree := le_of_not_gt (fun h ↦ (Finsupp.mem_support_iff.mp he) (hP e h))
  rcases hk.eq_or_lt with hh | hh
  · rw [hh,projective_curve_monomial_leading,projective_curve_monomial_leading]
  · simp only [projectiveParabolaPolynomial_monomial,coeff_mul_X_pow',if_neg (not_le.mpr hh)]

theorem projective_line_monomial {n : ℕ} (v : Fin n → ℂ) (e : Fin n →₀ ℕ) (r : ℝ) :
    projectiveParabolaPolynomial v 0 (MvPolynomial.monomial e r)=
      Polynomial.monomial e.degree ((r:ℂ)*∏ i, (v i)^(e i)) := by
  rw [projectiveParabolaPolynomial_monomial,←C_mul_X_pow_eq_monomial]
  simp only [Pi.zero_apply,map_zero,mul_zero,add_zero,←map_pow,←map_prod,←map_mul]

theorem projective_line_high_coeff {n k : ℕ} (v : Fin n → ℂ) (P : MvPolynomial (Fin n) ℝ)
    (hk : P.totalDegree < k) : (projectiveParabolaPolynomial v 0 P).coeff k=0 := by
  conv_lhs => rw [P.as_sum,map_sum,finsetSum_coeff]
  apply sum_eq_zero
  intro e he
  have H : e.degree < k := (MvPolynomial.le_totalDegree he).trans_lt hk
  rw [projective_line_monomial,coeff_monomial,if_neg H.ne]

/-- A pure soft polynomial takes exactly its straight-line value if the
bend has zero soft component. -/
theorem projective_parabola_pure_soft {n : ℕ} (e : Fin 2 ↪ Fin n) (v w : Fin n → ℂ) (hw : ∀ i, w (e i)=0)
    (P : MvPolynomial (Fin 2) ℝ) :
    projectiveParabolaPolynomial v w (MvPolynomial.rename e P)=projectiveParabolaPolynomial v 0 (MvPolynomial.rename e P) := by
  have he : (projectiveParabolaPolynomial v w).comp (MvPolynomial.rename e).toRingHom=
      (projectiveParabolaPolynomial v 0).comp (MvPolynomial.rename e).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [projectiveParabolaPolynomial]
    · intro i; simp [projectiveParabolaPolynomial,hw]
  exact RingHom.congr_fun he P

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
