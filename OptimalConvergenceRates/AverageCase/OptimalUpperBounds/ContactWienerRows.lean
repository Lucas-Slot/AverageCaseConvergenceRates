import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ConicWienerDivision

/-! Division at the singular member of the vertex pencil. The pure vertical
row and the coefficient of X are retained as functions of Y. All remaining
mixed monomials divide by X²Y with norm at most one. -/

noncomputable section
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- The coefficient of `X^k` as a vertical Wiener series. -/
def wienerRow (k : ℕ) : BidiskWiener →L[ℝ] BidiskWiener :=
  coefficientSeriesLift (fun i ↦ if i.1 = k then seriesMonomial (0,i.2) else 0) 1
    (fun _ ↦ by split <;> simp)

@[simp] theorem wienerRow_monomial (k : ℕ) (i : ℕ × ℕ) :
    wienerRow k (seriesMonomial i) = if i.1 = k then seriesMonomial (0,i.2) else 0 :=
  coefficientSeriesLift_monomial ..

theorem wienerRow_le (k : ℕ) (f : BidiskWiener) : ‖wienerRow k f‖ ≤ ‖f‖ :=
  ((wienerRow k).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
    (coefficientSeriesLift_norm _ zero_le_one _))

@[simp] theorem wienerRow_zero : wienerRow 0 = wienerVertical := by
  apply coefficientSeries_ext
  rintro ⟨i,j⟩
  by_cases hi : i = 0 <;> simp_all

@[simp] theorem wienerVertical_row (k : ℕ) (f : BidiskWiener) :
    wienerVertical (wienerRow k f) = wienerRow k f := by
  have H : wienerVertical.comp (wienerRow k) = wienerRow k := by
    apply coefficientSeries_ext
    intro i
    by_cases h : i.1 = k <;> simp [h]
  exact congrArg (fun L : BidiskWiener →L[ℝ] BidiskWiener ↦ L f) H

theorem wienerRow_mul_vertical (k : ℕ) (f v : BidiskWiener) (hv : wienerVertical v = v) :
    wienerRow k (wienerMul f v) = wienerMul (wienerRow k f) v := by
  have H (j : ℕ) : (wienerRow k).comp (wienerShift (0,j)) =
      (wienerShift (0,j)).comp (wienerRow k) := by
    apply coefficientSeries_ext
    rintro ⟨i,l⟩
    by_cases hi : i = k <;> simp [hi]
  have h : (wienerRow k).comp ((wienerMul f).comp wienerVertical) =
      (wienerMul (wienerRow k f)).comp wienerVertical := by
    apply coefficientSeries_ext
    rintro ⟨i,j⟩
    by_cases hi : i = 0
    · subst i
      simpa [wienerMul_comm _ (seriesMonomial _)] using
        congrArg (fun L : BidiskWiener →L[ℝ] BidiskWiener ↦ L f) (H j)
    · simp [hi]
  simpa only [ContinuousLinearMap.comp_apply,hv] using
    congrArg (fun L : BidiskWiener →L[ℝ] BidiskWiener ↦ L v) h

/-- After removing the two lowest rows and the horizontal axis, the
remaining coefficients divide exactly by X²Y. -/
theorem contact_monomial_division (f : BidiskWiener) (h₀ : wienerVertical f = 0)
    (h₁ : wienerRow 1 f = 0) :
    wienerShift (2,1) (wienerBackward (2,1) f) + wienerLine f = f := by
  let R := wienerRemainder (2,1)
  have H : R = wienerLine + (1-wienerLine).comp wienerVertical +
      (1-wienerLine).comp ((wienerShift (1,0)).comp (wienerRow 1)) := by
    apply coefficientSeries_ext
    rintro ⟨i,j⟩
    by_cases h₀ : i = 0
    · subst i; simp [R,Prod.le_def]
    by_cases h₁ : i = 1
    · subst i; simp [R,Prod.le_def]
    have hi : 2 ≤ i := by omega
    by_cases hj : j = 0
    · subst j; simp [R,Prod.le_def,h₀,h₁]
    · simp [R,Prod.le_def,hi,h₀,h₁,hj,show 1 ≤ j by omega]
  have he := congrArg (fun L : BidiskWiener →L[ℝ] BidiskWiener ↦ L f) H
  have hr : R f = wienerLine f := by simpa [h₀,h₁] using he
  rw [← hr]
  exact wiener_monomial_division _ _

private theorem vertical_affine_part (g : BidiskWiener) :
    wienerVertical (wienerRemainder (0,2) g) =
      g (0,0) • seriesMonomial (0,0) + g (0,1) • seriesMonomial (0,1) := by
  let e (i : ℕ × ℕ) : BidiskWiener →L[ℝ] ℝ := lp.evalCLM ℝ _ 1 i
  have em (i j : ℕ × ℕ) : e i (seriesMonomial j) = if i = j then 1 else 0 := by
    change lp.single (E := fun _ : ℕ × ℕ ↦ ℝ) 1 j 1 i = _
    simp [lp.coeFn_single,Pi.single_apply]
  have H : wienerVertical.comp (wienerRemainder (0,2)) =
      (e (0,0)).smulRight (seriesMonomial (0,0)) +
      (e (0,1)).smulRight (seriesMonomial (0,1)) := by
    apply coefficientSeries_ext
    rintro ⟨i,j⟩
    rcases i with _|i
    · rcases j with _|_|j <;>
        simp [Prod.le_def,ContinuousLinearMap.smulRight_apply,em]
    · by_cases hj : 2 ≤ j <;> simp [Prod.le_def,hj,ContinuousLinearMap.smulRight_apply,em]
  exact congrArg (fun L : BidiskWiener →L[ℝ] BidiskWiener ↦ L g) H

/-- Uniform right division of a vertical row by Y²+c. The constant and
linear remainders give the free pure X coefficient and mixed parameter. -/
theorem vertex_row_division {c : ℝ} (hc : |c| ≤ 1/2) (f : BidiskWiener) :
    let q := conicDivisionOperator (0,2) (0,0) c f
    let V := wienerVertical q
    let g := f - c • q
    wienerShift (0,2) V + c • V +
        (g (0,0) • seriesMonomial (0,0) + g (0,1) • seriesMonomial (0,1)) =
      wienerVertical f ∧ ‖V‖ ≤ 2*‖f‖ ∧ |g (0,0)| ≤ 2*‖f‖ ∧ |g (0,1)| ≤ 2*‖f‖ := by
  intro q V g
  obtain ⟨he,_,hq,_⟩ := conic_division (0,2) (0,0) hc f
  have hzero : wienerShift (0,0) = 1 := by
    apply coefficientSeries_ext
    rintro ⟨i,j⟩; simp
  change wienerShift (0,2) q + c • wienerShift (0,0) q +
    wienerRemainder (0,2) (f - c • wienerShift (0,0) q) = f at he
  rw [hzero] at he
  have hn : ‖g‖ ≤ 2*‖f‖ := by
    apply (norm_sub_le ..).trans
    rw [norm_smul,Real.norm_eq_abs]
    have hh := mul_le_mul hc hq (norm_nonneg _) (by norm_num)
    linarith
  refine ⟨?_,((wienerVertical.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) wienerVertical_norm)).trans hq,?_,?_⟩
  · have H := congrArg (fun z ↦ wienerVertical z) he
    change wienerVertical (wienerShift (0,2) q + c • q +
      wienerRemainder (0,2) g) = wienerVertical f at H
    simpa only [map_add,map_smul,wienerVertical_shift,ite_true,vertical_affine_part] using H
  · exact (lp.norm_apply_le_norm (by norm_num : (1 : ENNReal) ≠ 0) g (0,0)).trans hn
  · exact (lp.norm_apply_le_norm (by norm_num : (1 : ENNReal) ≠ 0) g (0,1)).trans hn

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
