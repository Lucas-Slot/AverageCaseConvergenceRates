import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticAngularPolynomial
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HomogeneousWienerGradient

/-! Division by the circular quadratic after matching the two real
components at the complex direction. The quotient is split between
the two partials of the radial square. -/

noncomputable section

open Polynomial Complex Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def circleQuinticX (r : ℝ[X]) : ℝ[X] :=
  C (r.coeff 3-r.coeff 5)+C (r.coeff 4)*X+C (r.coeff 5)*X^2

def circleQuinticY (r : ℝ[X]) : ℝ[X] := C (r.coeff 2-r.coeff 4)

theorem circle_quintic_split (r : ℝ[X]) (hr : r.natDegree ≤ 5) (hz : circleEval r=0) :
    X*(1+X^2)*circleQuinticX r+(1+X^2)*circleQuinticY r=r := by
  let a := r.coeff 0-r.coeff 2+r.coeff 4
  let b := r.coeff 1-r.coeff 3+r.coeff 5
  have he : X*(1+X^2)*circleQuinticX r+(1+X^2)*circleQuinticY r+(C a+C b*X)=r := by
    conv_rhs => rw [r.as_sum_range_C_mul_X_pow' (show r.natDegree < 6 by omega)]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,a,b,circleQuinticX,circleQuinticY,map_add,map_sub]
    ring
  have hab := congrArg circleEval he
  simp only [map_add,map_mul,map_one,map_pow,circleEval_X,Complex.I_sq,add_neg_cancel,mul_zero,
    zero_mul,zero_add,circleEval_C,hz] at hab
  have ha : a=0 := by simpa using congrArg Complex.re hab
  have hb : b=0 := by simpa using congrArg Complex.im hab
  simpa only [ha,hb,map_zero,zero_mul,add_zero] using he

theorem circle_quintic_bounds (r : ℝ[X]) {B : ℝ} (hB : 0 ≤ B) (hr : ∀ i, |r.coeff i| ≤ B) :
    (circleQuinticX r).natDegree ≤ 2 ∧ (circleQuinticY r).natDegree ≤ 2 ∧
      ∀ i, |(circleQuinticX r).coeff i| ≤ 2*B ∧ |(circleQuinticY r).coeff i| ≤ 2*B := by
  have hX : (circleQuinticX r).natDegree ≤ 2 := by
    apply (natDegree_add_le ..).trans
    apply max_le
    · exact (natDegree_add_le ..).trans (max_le (by simp) ((natDegree_mul_le ..).trans (by simp)))
    · exact (natDegree_mul_le ..).trans (by simp)
  have hY : (circleQuinticY r).natDegree ≤ 2 := by simp [circleQuinticY]
  refine ⟨hX,hY,?_⟩
  have hsub (i j : ℕ) : |r.coeff i-r.coeff j| ≤ 2*B := (abs_sub ..).trans (by linarith only [hr i,hr j])
  intro i
  by_cases hi : i ≤ 2
  · interval_cases i <;> constructor <;> simp [circleQuinticX,circleQuinticY,Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.coeff_monomial,Polynomial.coeff_C,Polynomial.coeff_mul_X,hsub]
    <;> first | exact hsub _ _ | linarith only [hr 4,hr 5,hB]
  · rw [coeff_eq_zero_of_natDegree_lt (hX.trans_lt (lt_of_not_ge hi)),coeff_eq_zero_of_natDegree_lt (hY.trans_lt (lt_of_not_ge hi))]
    simp [hB,show 0 ≤ 2*B by positivity]

def circleInterpolation (z : ℂ) : ℝ[X] := C z.re+C z.im*X

theorem circle_interpolation (z : ℂ) : circleEval (circleInterpolation z)=z := by
  simp [circleInterpolation,Complex.re_add_im]

theorem circle_interpolation_degree (z : ℂ) : (circleInterpolation z).natDegree ≤ 1 :=
  (natDegree_add_le ..).trans (max_le (by simp) ((natDegree_mul_le ..).trans (by simp)))

theorem circle_interpolation_coeff (z : ℂ) (i : ℕ) : |(circleInterpolation z).coeff i| ≤ ‖z‖ := by
  by_cases hi : i ≤ 1
  · interval_cases i <;> simp [circleInterpolation,coeff_C,coeff_mul_X,Complex.abs_re_le_norm,Complex.abs_im_le_norm]
  · rw [coeff_eq_zero_of_natDegree_lt ((circle_interpolation_degree z).trans_lt (lt_of_not_ge hi)),abs_zero]
    exact norm_nonneg _

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
