import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TransversePerturbedDivision
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexPolynomialCutoff

/-! Finite polynomial parameters in the transverse homotopy. The parameter
space carries its coefficient one-norm and rescales its vertical axis by t.
Truncation preserves the four mixed slots exactly. -/

noncomputable section

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

abbrev TransverseIndex (N : ℕ) := Fin (N+3) × Fin 3
abbrev TransverseParameters (N : ℕ) := CoefficientSeries (TransverseIndex N)

instance transverseParameters_finiteDimensional (N : ℕ) : FiniteDimensional ℝ (TransverseParameters N) :=
  FiniteDimensional.of_injective
    (LinearMap.pi fun i : TransverseIndex N ↦ (lp.evalCLM ℝ (fun _ : TransverseIndex N ↦ ℝ) 1 i).toLinearMap)
    (fun _ _ h ↦ lp.ext h)

def transverseIndex {N : ℕ} (i : TransverseIndex N) : ℕ × ℕ := (i.1.val,i.2.val)

def transverseExpand (N : ℕ) : TransverseParameters N →L[ℝ] BidiskWiener :=
  coefficientSeriesLift (fun i ↦ seriesMonomial (transverseIndex i)) 1 (by simp)

def transverseRead (N : ℕ) : BidiskWiener →L[ℝ] TransverseParameters N :=
  coefficientSeriesLift (fun i : ℕ × ℕ ↦ if h : i.1 < N+3 ∧ i.2 < 3 then
    seriesMonomial ((⟨i.1,h.1⟩,⟨i.2,h.2⟩) : TransverseIndex N) else 0) 1
    (fun _ ↦ by split <;> simp)

def transverseCutoff (N : ℕ) := (transverseExpand N).comp (transverseRead N)

@[simp] theorem transverseCutoff_monomial (N : ℕ) (i : ℕ × ℕ) :
    transverseCutoff N (seriesMonomial i) =
      if i.1 < N+3 ∧ i.2 < 3 then seriesMonomial i else 0 := by
  by_cases h : i.1 < N+3 ∧ i.2 < 3 <;> simp [transverseCutoff,transverseRead,transverseExpand,h,transverseIndex]

theorem vertexAxisScale_monomial (s : ℝ) (i : ℕ × ℕ) :
    vertexAxisScale s (seriesMonomial i) = (if i.1 = 0 then s else 1) • seriesMonomial i := by
  by_cases hi : i.1 = 0 <;> simp [vertexAxisScale_apply,hi,sub_smul]

theorem vertexAxisScale_norm_le {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) : ‖vertexAxisScale s‖ ≤ 1 := by
  let M (i : ℕ × ℕ) := (if i.1 = 0 then s else 1) • seriesMonomial i
  have hm (i : ℕ × ℕ) : ‖M i‖ ≤ 1 := by
    by_cases h : i.1 = 0 <;> simp [M,h,norm_smul,Real.norm_of_nonneg hs,hs']
  have he : vertexAxisScale s = coefficientSeriesLift M 1 hm := by
    apply coefficientSeries_ext
    intro i
    simp [vertexAxisScale_monomial,M]
  exact he ▸ coefficientSeriesLift_norm _ zero_le_one _

def transversePolynomial (N : ℕ) (t : ℝ) := (vertexAxisScale t).comp (transverseExpand N)

def transverseParameterRate (N : ℕ) (t : ℝ) := (transverseRead N).comp (vertexAxisScale t⁻¹)

theorem transverseParameterRate_bound (N : ℕ) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (f : BidiskWiener) :
    ‖transverseParameterRate N t f‖ ≤ vertexWeight t f := by
  apply ((transverseRead N).le_opNorm _).trans
  exact (mul_le_of_le_one_left (norm_nonneg _) (coefficientSeriesLift_norm _ zero_le_one _)).trans
    (vertexAxisScale_weight ht ht' f).2

theorem transversePolynomial_rate (N : ℕ) {t : ℝ} (ht : 0 < t) (f : BidiskWiener) :
    transversePolynomial N t (transverseParameterRate N t f) = transverseCutoff N f := by
  have H : (transversePolynomial N t).comp (transverseParameterRate N t) = transverseCutoff N := by
    apply coefficientSeries_ext
    intro i
    change vertexAxisScale t (transverseCutoff N (vertexAxisScale t⁻¹ (seriesMonomial i))) = _
    by_cases hx : i.1 < N+3 <;> by_cases hy : i.2 < 3 <;> by_cases hi : i.1 = 0 <;>
      simp [vertexAxisScale_monomial,hx,hy,hi,smul_smul,ht.ne']
  exact congrArg (fun L : BidiskWiener →L[ℝ] BidiskWiener ↦ L f) H

/-- Only the horizontal univariate tail is discarded. -/
theorem transverse_cutoff_tail_eq (N : ℕ) (f : BidiskWiener) (hf : transverseLow f = f) :
    f-transverseCutoff N f = wienerLine f-vertexCutoff (N+2) (wienerLine f) := by
  have H : (1-transverseCutoff N).comp transverseLow =
      (wienerLine-(vertexCutoff (N+2)).comp wienerLine).comp transverseLow := by
    apply coefficientSeries_ext
    rintro ⟨i,j⟩
    by_cases h : i < N+3
    · have h' : i ≤ N+2 := by omega
      by_cases hj : j = 0
      · subst j; simp [transverseLow,Prod.le_def,h,h',vertexCutoff]
      · by_cases hi : 2 ≤ i <;> by_cases hj' : 3 ≤ j <;> simp [transverseLow,h,h',hj,hi,hj',
          Prod.le_def,show 1 ≤ j by omega,vertexCutoff,Nat.lt_of_not_ge]
    · have hi : 2 ≤ i := by omega
      have h' : ¬ i ≤ N+2 := by omega
      by_cases hj : j = 0
      · subst j; simp [transverseLow,Prod.le_def,h,h',vertexCutoff]
      · simp [transverseLow,Prod.le_def,h,h',hi,hj,show 1 ≤ j by omega,vertexCutoff]
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply,hf] using
    congrArg (fun L : BidiskWiener →L[ℝ] BidiskWiener ↦ L f) H

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
