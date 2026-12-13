import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.DirectionalWienerDivision
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerEvaluation

/-! Division of the analytic tail by the six quintic monomials. Each Taylor
coefficient is assigned once, so every quotient has coefficient norm at most
that of the input on the same complex bidisk. -/

noncomputable section

open Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private def quinticQuotientColumn (i : Fin 6) (v : ℕ × ℕ) : BidiskWiener :=
  if 5 ≤ v.1+v.2 ∧ i=lineQuinticIndex v then seriesMonomial (lineQuinticShift v) else 0

private theorem quinticQuotientColumn_norm (i : Fin 6) (v : ℕ × ℕ) :
    ‖quinticQuotientColumn i v‖ ≤ 1 := by
  unfold quinticQuotientColumn
  split_ifs <;> simp

/-- Bounded analytic coefficients in the homogeneous division of any tail of order five. -/
theorem quintic_wiener_quotients (F : BidiskWiener) :
    ∃ Q : Fin 6 → BidiskWiener, (∀ i, ‖Q i‖ ≤ ‖F‖) ∧
      wienerLow F + ∑ i : Fin 6, wienerShift (i.val,5-i.val) (Q i) = F := by
  let L (i : Fin 6) := coefficientSeriesLift (quinticQuotientColumn i) 1 (quinticQuotientColumn_norm i)
  have he : wienerLow + ∑ i : Fin 6, (wienerShift (i.val,5-i.val)).comp (L i) =
      ContinuousLinearMap.id ℝ BidiskWiener := by
    apply coefficientSeries_ext
    intro v
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply,L,wienerLow,coefficientSeriesLift_monomial]
    by_cases h : 5 ≤ v.1+v.2
    · have hlow : ¬v.1+v.2 ≤ 4 := by omega
      simp only [wienerLowColumn,if_neg hlow,zero_add,quinticQuotientColumn,h,true_and,
        apply_ite, map_zero]
      simpa only [Finset.sum_ite_eq',Finset.mem_univ,if_true,wienerShift_monomial] using
        congrArg (fun w : ℕ × ℕ ↦ seriesMonomial w)
          ((add_comm _ _).trans (lineQuintic_split v h))
    · have hlow : v.1+v.2 ≤ 4 := by omega
      simp [wienerLowColumn,hlow,quinticQuotientColumn,h]
  refine ⟨fun i ↦ L i F,fun i ↦ ((L i).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (coefficientSeriesLift_norm _ zero_le_one _)),?_⟩
  simpa only [ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply] using congrArg (fun A : BidiskWiener →L[ℝ] BidiskWiener ↦ A F) he

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
