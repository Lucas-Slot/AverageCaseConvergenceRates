import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ContactWienerRows
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerEvaluation

/-! # Preparation in the horizontal variable in the real bidisk Wiener algebra -/

noncomputable section

open Set Metric
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- A small perturbation of a horizontal monomial has a distinguished polynomial
after multiplication by a unit near one. The polynomial has analytic transverse coefficients. -/
theorem horizontal_wiener_preparation (n : ℕ) (E : BidiskWiener) (hE : ‖E‖ ≤ 1/4) :
    ∃ V P : BidiskWiener, ‖V - seriesMonomial (0,0)‖ ≤ 2*‖E‖ ∧ ‖P‖ ≤ 2*‖E‖ ∧
      wienerRemainder (n,0) P = P ∧
      wienerMul (seriesMonomial (n,0)+E) V = seriesMonomial (n,0)+P := by
  let Q := wienerBackward (n,0)
  let L := wienerRemainder (n,0)
  let D := Q.comp (wienerMul E)
  have hQ : ‖Q‖ ≤ 1 := wienerBackward_norm _
  have hL : ‖L‖ ≤ 1 := wienerRemainder_norm _
  have hD : ‖D‖ ≤ ‖E‖ := (Q.opNorm_comp_le _).trans ((mul_le_of_le_one_left
    (norm_nonneg _) hQ).trans (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (wienerMul_bound E)))
  obtain ⟨J, hJ, hsol⟩ := small_operator_inverse D (hD.trans (by linarith))
  let I₀ : BidiskWiener := seriesMonomial (0,0)
  let V := J I₀
  let R := wienerMul E V
  have hV : ‖V‖ ≤ 2 := by
    simpa [V,I₀] using (J.le_opNorm I₀).trans (mul_le_mul_of_nonneg_right hJ (norm_nonneg I₀))
  have hR : ‖R‖ ≤ 2*‖E‖ :=
    (wienerMul_bound E V).trans ((mul_le_mul_of_nonneg_left hV (norm_nonneg E)).trans_eq (mul_comm ..))
  have hv : V + Q R = I₀ := hsol I₀
  have hi : L.comp L = L := by
    apply coefficientSeries_ext
    intro i
    by_cases h : (n,0) ≤ i <;> simp [L,h]
  refine ⟨V, L R, ?_, ?_, congrArg (fun T : BidiskWiener →L[ℝ] BidiskWiener ↦ T R) hi, ?_⟩
  · have hh : V-I₀ = -(Q R) := by rw [← hv]; abel
    rw [show (seriesMonomial (0,0) : BidiskWiener) = I₀ from rfl, hh, norm_neg]
    exact (Q.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hQ).trans hR)
  · exact (L.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hL).trans hR)
  · have he := wiener_monomial_division (n,0) R
    have hh := congrArg (wienerShift (n,0)) hv
    have ho : wienerShift (n,0) I₀ = seriesMonomial (n,0) := by simp [I₀, Prod.mk_add_mk]
    rw [map_add, ho] at hh
    rw [map_add, ContinuousLinearMap.add_apply, wienerMul_monomial]
    change wienerShift (n,0) V + R = seriesMonomial (n,0) + L R
    change wienerShift (n,0) (Q R) + L R = R at he
    calc _ = wienerShift (n,0) V + (wienerShift (n,0) (Q R) + L R) := congrArg _ he.symm
         _ = _ := by rw [← add_assoc, hh]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
