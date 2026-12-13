import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TransversePolynomialSpace
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerMovingEvaluation
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerGradientSeries

/-! Derivatives of the weighted finite polynomial in the transverse
pencil. Only the horizontal derivative costs the cutoff degree. -/

noncomputable section

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem finite_coefficient_expansion {I : Type*} [Fintype I] [DecidableEq I] (s : CoefficientSeries I) :
    ∑ i, s i • seriesMonomial i = s := by
  have hh := (lp.hasSum_single (p := 1) (by norm_num) s).tsum_eq
  rw [tsum_fintype] at hh
  convert hh using 1
  apply Finset.sum_congr rfl
  intro i _
  ext j
  by_cases h : j = i <;> simp [seriesMonomial,lp.coeFn_single,Pi.single_apply,h]

def transverseRawX (N : ℕ) : TransverseParameters N →L[ℝ] BidiskWiener :=
  coefficientSeriesLift (fun i ↦ (i.1.val : ℝ) • seriesMonomial (i.1.val-1,i.2.val)) (N+2 : ℝ)
    (fun i ↦ by simpa [norm_smul] using (show (i.1.val : ℝ) ≤ N+2 by exact_mod_cast (show i.1.val ≤ N+2 by omega)))

def transverseRawY (N : ℕ) : TransverseParameters N →L[ℝ] BidiskWiener :=
  coefficientSeriesLift (fun i ↦ (i.2.val : ℝ) • seriesMonomial (i.1.val,i.2.val-1)) 2
    (fun i ↦ by simpa [norm_smul] using (show (i.2.val : ℝ) ≤ 2 by exact_mod_cast (show i.2.val ≤ 2 by omega)))

def transverseParameterY (N : ℕ) (t : ℝ) := (vertexAxisScale t).comp (transverseRawY N)

theorem transversePolynomial_gradient {N : ℕ} (t : ℝ) (s : TransverseParameters N) :
    HasWienerGradient (wienerEval (transversePolynomial N t s))
      (transverseRawX N s,transverseParameterY N t s) := by
  let e (i : TransverseIndex N) := seriesMonomial i
  let P := transversePolynomial N t
  let L := transverseRawX N
  let M := transverseParameterY N t
  have hcol (i : TransverseIndex N) :
      HasWienerGradient (wienerEval (P (e i))) (L (e i),M (e i)) := by
    let a : ℝ := if i.1.val = 0 then t else 1
    have H := wiener_monomial_gradient (transverseIndex i) a
    by_cases h : i.1.val = 0 <;>
      simpa [e,P,L,M,a,transversePolynomial,transverseExpand,transverseIndex,transverseParameterY,
        transverseRawX,transverseRawY,vertexAxisScale_monomial,monomialGradient,h,smul_smul,mul_comm] using H
  have hh := HasWienerGradient.tsum
    (F := fun i ↦ s i • P (e i)) (G := fun i ↦ s i • (L (e i),M (e i)))
    (hasSum_fintype _).summable (hasSum_fintype _).summable (fun i ↦ (hcol i).smul_series _)
  simp only [tsum_fintype] at hh
  have H (T : TransverseParameters N →L[ℝ] BidiskWiener) : ∑ i, s i • T (e i) = T s := by
    simpa only [e,map_sum,map_smul] using congrArg T (finite_coefficient_expansion s)
  have he : ∑ i, s i • (L (e i),M (e i)) = (L s,M s) := by
    apply Prod.ext <;> simp [Prod.fst_sum,Prod.snd_sum,H]
  rwa [H,he] at hh

theorem transversePolynomial_bounds {N : ℕ} {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (s : TransverseParameters N) :
    ‖transversePolynomial N t s‖ ≤ ‖s‖ ∧ ‖transverseRawX N s‖ ≤ (N+2 : ℝ)*‖s‖ ∧
    ‖transverseParameterY N t s‖ ≤ 2*‖s‖ ∧
    ‖wienerVertical (transversePolynomial N t s)‖ ≤ t*‖s‖ ∧
    ‖wienerVertical (transverseParameterY N t s)‖ ≤ 2*t*‖s‖ := by
  have hn : ‖transverseExpand N s‖ ≤ ‖s‖ := ((transverseExpand N).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (coefficientSeriesLift_norm _ zero_le_one _))
  have hs (f : BidiskWiener) : ‖vertexAxisScale t f‖ ≤ ‖f‖ := ((vertexAxisScale t).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (vertexAxisScale_norm_le ht ht'))
  have hv (f : BidiskWiener) : ‖wienerVertical (vertexAxisScale t f)‖ ≤ t*‖f‖ := by
    rw [vertical_vertexAxisScale,norm_smul,Real.norm_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left ((wienerVertical.le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) wienerVertical_norm)) ht
  have hx : ‖transverseRawX N s‖ ≤ (N+2 : ℝ)*‖s‖ := ((transverseRawX N).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (coefficientSeriesLift_norm _ (by positivity : 0 ≤ (N+2 : ℝ)) _) (norm_nonneg _))
  have hy : ‖transverseRawY N s‖ ≤ 2*‖s‖ := ((transverseRawY N).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (coefficientSeriesLift_norm _ (by norm_num : (0 : ℝ) ≤ 2) _) (norm_nonneg _))
  exact ⟨(hs _).trans hn,hx,(hs _).trans hy,(hv _).trans (mul_le_mul_of_nonneg_left hn ht),
    (hv _).trans ((mul_le_mul_of_nonneg_left hy ht).trans_eq (by ring))⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
