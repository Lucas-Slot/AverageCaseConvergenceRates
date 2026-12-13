import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerResolvent
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerAxisProjection

/-! Division in the bidisk Wiener algebra by a monomial plus a small
monomial. For the hyperbola the divisor is XY+a. The contact inverse
uses X²Y+bX. The quotient and remainder bounds are uniform at zero. -/

noncomputable section
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def wienerBackward (v : ℕ × ℕ) : BidiskWiener →L[ℝ] BidiskWiener :=
  coefficientSeriesLift (fun i ↦ if v ≤ i then seriesMonomial (i-v) else 0) 1
    (fun _ ↦ by split <;> simp)

def wienerRemainder (v : ℕ × ℕ) : BidiskWiener →L[ℝ] BidiskWiener :=
  coefficientSeriesLift (fun i ↦ if v ≤ i then 0 else seriesMonomial i) 1
    (fun _ ↦ by split <;> simp)

@[simp] theorem wienerBackward_monomial (v i : ℕ × ℕ) :
    wienerBackward v (seriesMonomial i) = if v ≤ i then seriesMonomial (i-v) else 0 :=
  coefficientSeriesLift_monomial ..

@[simp] theorem wienerRemainder_monomial (v i : ℕ × ℕ) :
    wienerRemainder v (seriesMonomial i) = if v ≤ i then 0 else seriesMonomial i :=
  coefficientSeriesLift_monomial ..

theorem wienerBackward_norm (v : ℕ × ℕ) : ‖wienerBackward v‖ ≤ 1 :=
  coefficientSeriesLift_norm _ zero_le_one _

theorem wienerRemainder_norm (v : ℕ × ℕ) : ‖wienerRemainder v‖ ≤ 1 :=
  coefficientSeriesLift_norm _ zero_le_one _

theorem wiener_monomial_division (v : ℕ × ℕ) (f : BidiskWiener) :
    wienerShift v (wienerBackward v f)+wienerRemainder v f = f := by
  have H : (wienerShift v).comp (wienerBackward v)+wienerRemainder v = 1 := by
    apply coefficientSeries_ext
    intro i
    by_cases h : v ≤ i
    · have he : v+(i-v) = i := Prod.ext (Nat.add_sub_of_le h.1) (Nat.add_sub_of_le h.2)
      simp [h, he]
    · simp [h]
  exact congrArg (fun L : BidiskWiener →L[ℝ] BidiskWiener ↦ L f) H

theorem wienerBackward_remainder (v : ℕ × ℕ) (f : BidiskWiener) :
    wienerBackward v (wienerRemainder v f) = 0 := by
  have H : (wienerBackward v).comp (wienerRemainder v) = 0 := by
    apply coefficientSeries_ext
    intro i
    by_cases h : v ≤ i <;> simp [h]
  exact congrArg (fun L : BidiskWiener →L[ℝ] BidiskWiener ↦ L f) H

def conicDivisionOperator (v w : ℕ × ℕ) (a : ℝ) : BidiskWiener →L[ℝ] BidiskWiener :=
  (neumannResolvent (a • (wienerBackward v).comp (wienerShift w))).comp (wienerBackward v)

def conicRemainderOperator (v w : ℕ × ℕ) (a : ℝ) : BidiskWiener →L[ℝ] BidiskWiener :=
  (wienerRemainder v).comp (1 - a • (wienerShift w).comp (conicDivisionOperator v w a))

theorem conic_division (v w : ℕ × ℕ) {a : ℝ} (ha : |a| ≤ 1/2) (f : BidiskWiener) :
    let q := conicDivisionOperator v w a f
    let r := conicRemainderOperator v w a f
    wienerShift v q + a • wienerShift w q + r = f ∧
      wienerBackward v r = 0 ∧ ‖q‖ ≤ 2*‖f‖ ∧ ‖r‖ ≤ (1+2*|a|)*‖f‖ := by
  intro q r
  let D := a • (wienerBackward v).comp (wienerShift w)
  have hc : ‖(wienerBackward v).comp (wienerShift w)‖ ≤ 1 :=
    ((wienerBackward v).opNorm_comp_le _).trans ((mul_le_mul (wienerBackward_norm _) (wienerShift_norm _)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hD : ‖D‖ ≤ 1/2 := by
    rw [show ‖D‖ = |a| * ‖(wienerBackward v).comp (wienerShift w)‖ by rw [← Real.norm_eq_abs, ← norm_smul]]
    exact (mul_le_of_le_one_right (abs_nonneg _) hc).trans ha
  obtain ⟨hi, _, hn⟩ := neumannResolvent_inverse D hD
  have hq : ‖q‖ ≤ 2*‖f‖ := by
    change ‖neumannResolvent D (wienerBackward v f)‖ ≤ _
    exact ((neumannResolvent D).le_opNorm _).trans (mul_le_mul hn
      (((wienerBackward v).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (wienerBackward_norm _)))
      (norm_nonneg _) (by norm_num))
  have hshift : ‖wienerShift w q‖ ≤ ‖q‖ := ((wienerShift w).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (wienerShift_norm _))
  let g := f - a • wienerShift w q
  have hh := congrArg (fun L : BidiskWiener →L[ℝ] BidiskWiener ↦ L (wienerBackward v f)) hi
  change q+a • wienerBackward v (wienerShift w q) = wienerBackward v f at hh
  have hb : wienerBackward v g = q := by
    simp only [g, map_sub, map_smul, ← hh, add_sub_cancel_right]
  change wienerShift v q+a • wienerShift w q+wienerRemainder v g = f ∧ _
  refine ⟨?_, wienerBackward_remainder v g, hq, ?_⟩
  · have H := wiener_monomial_division v g
    rw [hb] at H
    dsimp only [g] at H
    calc _ = (wienerShift v q+wienerRemainder v g)+a • wienerShift w q := by abel
         _ = f := by rw [H, sub_add_cancel]
  · change ‖wienerRemainder v g‖ ≤ _
    apply ((wienerRemainder v).le_opNorm _).trans
    apply (mul_le_of_le_one_left (norm_nonneg _) (wienerRemainder_norm _)).trans
    apply (norm_sub_le ..).trans
    rw [norm_smul, Real.norm_eq_abs]
    have H := mul_le_mul_of_nonneg_left (hshift.trans hq) (abs_nonneg a)
    linarith only [H]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
