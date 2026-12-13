import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticLinePairAngularBounds
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellDrift

/-! Angular grid rows for a subtracted square of two lines. Its quartic
contribution has size exactly eight times the subtraction weight. -/

noncomputable section

open Complex Polynomial Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def ellipticLinePairReference (t : ℝ) (n m : ℂ) : ℝ[X] :=
  roundQuarticRow-C t*(ellipticNormalLine n*ellipticNormalLine m)^2

theorem elliptic_linepair_reference {t : ℝ} (ht : 0 ≤ t) {n m : ℂ} (hn : ‖n‖=1) (hm : ‖m‖=1) :
    let Q := ellipticLinePairReference t n m
    Q.natDegree ≤ 4 ∧ ‖circleEval (ellipticAngularDerivative 4 Q)‖=8*t ∧
      (∀ j, |(ellipticAngularDerivative 4 Q).coeff j| ≤ 256*t) ∧
      ∀ j, |Q.coeff j-roundQuarticRow.coeff j| ≤ 16*t := by
  intro Q
  let V := (ellipticNormalLine n*ellipticNormalLine m)^2
  obtain ⟨hd,hb,hang,hcirc⟩ := elliptic_linepair_polynomial_bounds hn hm
  have hr : roundQuarticRow=C (1/4:ℝ)*(1+X^2)^2 := by
    apply Polynomial.funext
    intro x
    simp [roundQuarticRow,eval_monomial]; ring
  have hrd : roundQuarticRow.natDegree ≤ 4 := by
    rw [hr]
    apply (natDegree_C_mul_le ..).trans
    apply (natDegree_pow_le ..).trans
    have H : ((1:ℝ[X])+X^2).natDegree ≤ 2 := natDegree_add_le _ _ |>.trans (by simp)
    omega
  have ha : ellipticAngularDerivative 4 Q = -(C t*ellipticAngularDerivative 4 V) := by
    have hsub : ellipticAngularDerivative 4 Q = ellipticAngularDerivative 4 roundQuarticRow -
        ellipticAngularDerivative 4 (C t*V) := by
      simp only [ellipticAngularDerivative,Q,ellipticLinePairReference,V,map_sub]; ring
    rw [hsub,hr,(elliptic_radial_angular 0 _).2,zero_sub,elliptic_angular_const_mul]
  refine ⟨(natDegree_sub_le ..).trans (max_le hrd ((natDegree_C_mul_le ..).trans hd)),?_,?_,?_⟩
  · rw [ha,map_neg,map_mul,circleEval_C,norm_neg,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht,hcirc,mul_comm]
  · intro j
    rw [ha,coeff_neg,coeff_C_mul,abs_neg,abs_mul,abs_of_nonneg ht,mul_comm (256:ℝ)]
    exact mul_le_mul_of_nonneg_left (hang j) ht
  · intro j
    simp only [Q,ellipticLinePairReference,coeff_sub,coeff_C_mul,sub_sub_cancel_left,abs_neg,abs_mul,abs_of_nonneg ht]
    exact (mul_le_mul_of_nonneg_left (hb j) ht).trans_eq (mul_comm ..)

def ellipticLinePairRows (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ) (Q : ℝ[X]) (i : Fin 4) :=
  if i=2 then 0 else ellipticReferenceRows p Q i

theorem elliptic_linepair_rows_error (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ)
    {Q : ℝ[X]} (hd : Q.natDegree ≤ 4) {d e : ℝ} (hd₀ : 0 ≤ d) (he₀ : 0 ≤ e)
    (h₃ : ∀ i, ‖(realBinaryRow p 3).coeff i‖ ≤ d)
    (h₄ : ∀ i : Fin 5, |(realBinaryRow p 4).coeff i-Q.coeff i| ≤ e)
    {s : ℝ} (hs : 1 ≤ s) :
    ‖angularSeriesAt s (ellipticTaylorRows p)-angularSeriesAt s (ellipticLinePairRows p Q)‖ ≤
      ‖ellipticRotation‖*(20*e+12*d) := by
  have hs₀ := zero_lt_one.trans_le hs
  have hcoef : 0 ≤ s^2/s^3 := by positivity
  have hrat : s^2/s^3 ≤ 1 := (div_le_one (pow_pos hs₀ 3)).mpr (pow_le_pow_right₀ hs (by decide))
  have hrow : angularSeriesAt s (ellipticReferenceRows p Q)-angularSeriesAt s (ellipticLinePairRows p Q) =
      (s^2/s^3) • homogeneousWiener 3 (ellipticAngularDerivative 3 (realBinaryRow p 3)) := by
    unfold angularSeriesAt
    rw [←sum_sub_distrib,sum_eq_single (2:Fin 4)]
    · simp [ellipticLinePairRows,ellipticReferenceRows,ellipticTaylorRows,angularPolynomialAt,
        ←Polynomial.smul_eq_C_mul]
    · intro i _ hi
      simp [angularPolynomialAt,ellipticLinePairRows,hi]
    · simp
  have hgrad := (homogeneousWiener_estimate 3 (realBinaryRow p 3) (binaryRow_degree _) hd₀ h₃).2
  have hval : ‖homogeneousWiener 3 (ellipticAngularDerivative 3 (realBinaryRow p 3))‖ ≤ ‖ellipticRotation‖*(12*d) := by
    rw [←elliptic_rotation_homogeneous 3 (by decide) (realBinaryRow p 3) (binaryRow_degree _)]
    exact (ellipticRotation.le_opNorm _).trans (mul_le_mul_of_nonneg_left (by convert hgrad using 1 <;> norm_num <;> ring) (norm_nonneg _))
  apply (norm_sub_le_norm_sub_add_norm_sub _ (angularSeriesAt s (ellipticReferenceRows p Q)) _).trans
  rw [hrow,norm_smul,Real.norm_of_nonneg hcoef]
  exact (add_le_add (elliptic_reference_error p hd he₀ h₄ hs₀)
    ((mul_le_of_le_one_left (norm_nonneg _) hrat).trans hval)).trans_eq (by ring)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
