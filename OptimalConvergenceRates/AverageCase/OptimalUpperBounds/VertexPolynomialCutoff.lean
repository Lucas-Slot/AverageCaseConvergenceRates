import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ContactWienerRows
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerSubstitution

/-! The retained univariate polynomial and its derivative in the contact
deformation. Substitution on the inner chart makes the discarded tail
exponentially small in the cutoff degree. -/

noncomputable section
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def vertexCutoff (N : ℕ) : BidiskWiener →L[ℝ] BidiskWiener :=
  coefficientSeriesLift (fun i : ℕ × ℕ ↦ if i.2 = 0 ∧ i.1 ≤ N then seriesMonomial (i.1,0) else 0) 1
    (fun _ ↦ by split <;> simp)

def vertexCutoffDerivative (N : ℕ) : BidiskWiener →L[ℝ] BidiskWiener :=
  coefficientSeriesLift (fun i : ℕ × ℕ ↦ if i.2 = 0 ∧ i.1 ≤ N then
    (i.1 : ℝ) • seriesMonomial (i.1-1,0) else 0) N (fun i ↦ by
      split_ifs with h
      · simpa [norm_smul] using (show (i.1 : ℝ) ≤ N by exact_mod_cast h.2)
      · simp)

theorem vertexCutoff_norm (N : ℕ) : ‖vertexCutoff N‖ ≤ 1 :=
  coefficientSeriesLift_norm _ zero_le_one _

theorem vertexCutoffDerivative_norm (N : ℕ) : ‖vertexCutoffDerivative N‖ ≤ N :=
  coefficientSeriesLift_norm _ (Nat.cast_nonneg _) _

/-- Substitution estimate for the discarded axis series, including substitute
coordinates that are themselves nonconstant analytic series. -/
theorem vertex_cutoff_tail (N : ℕ) (f : BidiskWiener) (hf : wienerLine f = f)
    {Z : BidiskWiener × BidiskWiener} (hZ : ‖Z‖ ≤ 1) {q : ℝ} (hq : ‖Z.1‖ ≤ q) (hq' : q ≤ 1) :
    ‖wienerSubst (f - vertexCutoff N f) Z‖ ≤ q^(N+1)*‖f‖ := by
  let L := (wienerSubstMap Z hZ).comp (wienerLine - vertexCutoff N)
  have hq₀ := (norm_nonneg _).trans hq
  have hp (k : ℕ) : ‖wienerPow Z.1 k‖ ≤ q^k := by
    induction k with
    | zero => simp [wienerPow]
    | succ k ih =>
      rw [pow_succ']
      exact (wienerMul_bound ..).trans (mul_le_mul hq ih (norm_nonneg _) hq₀)
  let M (i : ℕ × ℕ) := if i.2 = 0 ∧ N < i.1 then wienerSubstColumn Z i else 0
  have hM (i) : ‖M i‖ ≤ q^(N+1) := by
    dsimp [M]; split_ifs with h
    · apply (wienerMul_bound ..).trans
      calc
        _ ≤ q^i.1*1 := mul_le_mul (hp _) (wienerPow_norm ((le_max_right ..).trans hZ) _)
          (norm_nonneg _) (pow_nonneg hq₀ _)
        _ ≤ _ := by rw [mul_one]; exact pow_le_pow_of_le_one hq₀ hq' h.2
    · simp [pow_nonneg hq₀]
  have hL : L = coefficientSeriesLift M (q^(N+1)) hM := by
    apply coefficientSeries_ext
    rintro ⟨i,j⟩
    by_cases hj : j = 0
    · subst j
      by_cases hi : i ≤ N
      · simp [L,M,vertexCutoff,wienerSubstMap,hi,not_lt_of_ge hi]
      · simp [L,M,vertexCutoff,wienerSubstMap,hi,lt_of_not_ge hi]
    · simp [L,M,vertexCutoff,wienerSubstMap,hj]
  have h := (L.le_opNorm f).trans (mul_le_mul_of_nonneg_right
    (hL ▸ coefficientSeriesLift_norm _ (pow_nonneg hq₀ _) _) (norm_nonneg _))
  change ‖wienerSubstMap Z hZ (wienerLine f - vertexCutoff N f)‖ ≤ _ at h
  rwa [hf] at h

private theorem finite_axis_lift (N : ℕ) (M : ℕ → BidiskWiener) {C : ℝ}
    (h : ∀ i : ℕ × ℕ, ‖if i.2 = 0 ∧ i.1 ≤ N then M i.1 else 0‖ ≤ C) (f : BidiskWiener) :
    coefficientSeriesLift (fun i : ℕ × ℕ ↦ if i.2 = 0 ∧ i.1 ≤ N then M i.1 else 0) C h f =
      ∑ j ∈ Finset.range (N+1), f (j,0) • M j := by
  let e (i : ℕ × ℕ) : BidiskWiener →L[ℝ] ℝ := lp.evalCLM ℝ _ 1 i
  have em (i j : ℕ × ℕ) : e i (seriesMonomial j) = if i = j then 1 else 0 := by
    change lp.single (E := fun _ : ℕ × ℕ ↦ ℝ) 1 j 1 i = _
    simp [Pi.single_apply]
  have H : coefficientSeriesLift (fun i : ℕ × ℕ ↦ if i.2 = 0 ∧ i.1 ≤ N then M i.1 else 0) C h = ∑ j ∈ Finset.range (N+1), (e (j,0)).smulRight (M j) := by
    apply coefficientSeries_ext
    rintro ⟨i,j⟩
    by_cases hj : j = 0
    · subst j
      simp [em,ContinuousLinearMap.smulRight_apply,ite_smul,Nat.lt_succ_iff]
    · simp [em,ContinuousLinearMap.smulRight_apply,hj,Ne.symm hj]
  have hval (i) : e i f = f i := rfl
  simpa only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,hval] using
    congrArg (fun L : BidiskWiener →L[ℝ] BidiskWiener ↦ L f) H

theorem vertexCutoff_finite (N : ℕ) (f : BidiskWiener) :
    vertexCutoff N f = ∑ j ∈ Finset.range (N+1), f (j,0) • seriesMonomial (j,0) := by
  exact finite_axis_lift N (fun j ↦ seriesMonomial (j,0)) (C := 1) (fun _ ↦ by split <;> simp) f

theorem vertexCutoffDerivative_finite (N : ℕ) (f : BidiskWiener) :
    vertexCutoffDerivative N f = ∑ j ∈ Finset.range (N+1),
      f (j,0) • ((j : ℝ) • seriesMonomial (j-1,0)) := by
  apply finite_axis_lift N (fun j ↦ (j : ℝ) • seriesMonomial (j-1,0))

/-- Reading a retained row at ordinate zero recovers its pure coefficient. -/
theorem wienerRow_coefficient (f : BidiskWiener) (k j : ℕ) :
    wienerRow k f (0,j) = f (k,j) := by
  let e (i : ℕ × ℕ) : BidiskWiener →L[ℝ] ℝ := lp.evalCLM ℝ _ 1 i
  have em (i l : ℕ × ℕ) : e i (seriesMonomial l) = if i = l then 1 else 0 := by
    change lp.single (E := fun _ : ℕ × ℕ ↦ ℝ) 1 l 1 i = _
    simp [Pi.single_apply]
  have H : (e (0,j)).comp (wienerRow k) = e (k,j) := by
    apply coefficientSeries_ext
    rintro ⟨i,l⟩
    by_cases h : i = k <;> simp [h,em,Ne.symm]
  exact congrArg (fun L : BidiskWiener →L[ℝ] ℝ ↦ L f) H

/-- The derivative of the retained polynomial evaluated on the genuine complex axis. -/
theorem vertexCutoff_hasDerivAt (N : ℕ) (f : BidiskWiener) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (fun x : ℂ ↦ wienerEval (vertexCutoff N f) (x,0))
      (wienerEval (vertexCutoffDerivative N f) (z,0)) z := by
  let P (x : ℂ) := ∑ j ∈ Finset.range (N+1), (f (j,0) : ℂ)*x^j
  have hv (x : ℂ) (hx : ‖x‖ ≤ 1) : wienerEval (vertexCutoff N f) (x,0) = P x := by
    rw [← wienerCharacter_eval _ (max_le hx (by simp)),vertexCutoff_finite,map_sum]
    simp [P,wienerCharacter,bidiskMonomial,Complex.real_smul]
  have hd : HasDerivAt P (∑ j ∈ Finset.range (N+1), (f (j,0) : ℂ)*
      (j*z^(j-1))) z := by
    apply HasDerivAt.fun_sum
    intro i _
    simpa using ((hasDerivAt_pow i z).const_mul (f (i,0) : ℂ))
  apply HasDerivAt.congr_of_eventuallyEq _ (by
    filter_upwards [continuous_norm.continuousAt.eventually_lt_const hz] with x hx using hv x hx.le)
  rw [← wienerCharacter_eval _ (max_le hz.le (by simp)),vertexCutoffDerivative_finite,map_sum]
  simpa [wienerCharacter,bidiskMonomial,Complex.real_smul] using hd

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
