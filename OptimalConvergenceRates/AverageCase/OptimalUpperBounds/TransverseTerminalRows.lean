import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TransversePolynomialGradient
import Mathlib.Algebra.Polynomial.BigOperators

/-! The retained parameter is an ordinary polynomial of degree at most two
in Y. Its coefficient polynomials cost at most `(t+|x|)‖s‖` on the real
interval, uniformly in the horizontal truncation degree. -/

noncomputable section

open Polynomial Finset Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def transverseCoefficient {N : ℕ} (t : ℝ) (s : TransverseParameters N) (i : TransverseIndex N) :=
  (if i.1.val = 0 then t else 1)*s i

def transverseRowPolynomial {N : ℕ} (t : ℝ) (s : TransverseParameters N) (j : ℕ) : ℝ[X] :=
  ∑ i : TransverseIndex N, if i.2.val = j then monomial i.1.val (transverseCoefficient t s i) else 0

theorem transverseRowPolynomial_degree {N : ℕ} (t : ℝ) (s : TransverseParameters N) (j : ℕ) :
    (transverseRowPolynomial t s j).natDegree ≤ N+2 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  split_ifs
  · exact (natDegree_monomial_le _).trans (show i.1.val ≤ N+2 by omega)
  · simp

theorem transverseRowPolynomial_eval {N : ℕ} (t : ℝ) (s : TransverseParameters N) (j : ℕ) (x : ℝ) :
    (transverseRowPolynomial t s j).eval x =
      ∑ i : TransverseIndex N, if i.2.val = j then transverseCoefficient t s i*x^i.1.val else 0 := by
  simp only [transverseRowPolynomial,eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp [eval_monomial]

theorem transverseRowPolynomial_bound {N : ℕ} {t : ℝ} (ht : 0 ≤ t) (s : TransverseParameters N)
    (j : ℕ) {x : ℝ} (hx : |x| ≤ 1) : |(transverseRowPolynomial t s j).eval x| ≤ (t+|x|)*‖s‖ := by
  rw [transverseRowPolynomial_eval]
  have hsum : ∑ i, ‖s i‖ = ‖s‖ := by simpa only [tsum_fintype] using (coefficient_norm_sum s).tsum_eq
  rw [← hsum,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum ?_)
  intro i _
  split_ifs with hj
  · by_cases hi : i.1.val = 0
    · simp [transverseCoefficient,hi,abs_mul,abs_of_nonneg ht,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) (abs_nonneg _)
    · have hpow : |x|^i.1.val ≤ |x| := by
        simpa using pow_le_pow_of_le_one (abs_nonneg x) hx (show 1 ≤ i.1.val by omega)
      simp only [transverseCoefficient,hi,if_false,one_mul,abs_mul,abs_pow,Real.norm_eq_abs]
      simpa only [mul_comm |s i|] using mul_le_mul_of_nonneg_right
        (hpow.trans (le_add_of_nonneg_left ht)) (abs_nonneg (s i))
  · simp only [abs_zero]
    positivity

theorem transversePolynomial_expansion {N : ℕ} (t : ℝ) (s : TransverseParameters N) :
    transversePolynomial N t s =
      ∑ i : TransverseIndex N, transverseCoefficient t s i • seriesMonomial (transverseIndex i) := by
  have H := congrArg (transversePolynomial N t) (finite_coefficient_expansion s)
  simpa only [map_sum,map_smul,transversePolynomial,ContinuousLinearMap.comp_apply,transverseExpand,
    coefficientSeriesLift_monomial,vertexAxisScale_monomial,smul_smul,transverseCoefficient,
    transverseIndex,mul_comm] using H.symm

theorem transversePolynomial_real {N : ℕ} (t : ℝ) (s : TransverseParameters N) (x y : ℝ)
    (hz : ‖((x : ℂ),(y : ℂ))‖ ≤ 1) :
    wienerEval (transversePolynomial N t s) (x,y) =
      (((transverseRowPolynomial t s 0).eval x + (transverseRowPolynomial t s 1).eval x*y +
        (transverseRowPolynomial t s 2).eval x*y^2 : ℝ) : ℂ) := by
  have hm (i : TransverseIndex N) : wienerCharacter ((x : ℂ),(y : ℂ)) hz (seriesMonomial (transverseIndex i)) =
      (x : ℂ)^i.1.val*(y : ℂ)^i.2.val := coefficientSeriesLift_monomial ..
  rw [← wienerCharacter_eval _ hz,transversePolynomial_expansion,map_sum]
  simp only [map_smul,hm,Complex.real_smul,transverseRowPolynomial_eval]
  push_cast
  rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hi : i.2.val = 0 ∨ i.2.val = 1 ∨ i.2.val = 2 := by omega
  rcases hi with h|h|h <;> simp [h] <;> ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
