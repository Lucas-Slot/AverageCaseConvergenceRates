import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedQuarticDyadicBins

/-! Scale-covariance of depression and uniform separation from pure fourth powers
in the normalized quartic charts above the physical floor. -/

noncomputable section

open Set Metric Filter
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private abbrev Quartic := Fin 5 → ℝ

theorem quarticShear_bin (q : Quartic) {A J : ℝ} (hA : A ≠ 0) (hJ : J ≠ 0) (b s : ℝ) :
    quarticShear (shearBinQuartic q A J b) s = shearBinQuartic q A J (b + J*s) := by
  ext i
  fin_cases i <;> simp [quarticShear, shearBinQuartic, binaryQuarticValue]
    <;> field_simp <;> ring

def depressedQuartic (q : Quartic) := quarticShear q (depressionShear q)

theorem depressedQuartic_bin (q : Quartic) {A J : ℝ} (hA : A ≠ 0) (hJ : J ≠ 0)
    (hq : q 0 ≠ 0) (b : ℝ) (i : Fin 5) :
    depressedQuartic (shearBinQuartic q A J b) i = depressedQuartic q i / (A * J^i.val) := by
  unfold depressedQuartic
  rw [quarticShear_bin q hA hJ]
  have H : b + J*depressionShear (shearBinQuartic q A J b) = depressionShear q := by
    simp [depressionShear, shearBinQuartic, quarticShear]
    field_simp
    ring
  rw [H]
  rfl

private theorem quartic_coefficients_unique {q u : Quartic}
    (h : ∀ x y, binaryQuarticValue q x y = binaryQuarticValue u x y) : q = u := by
  have H (x : ℝ) := h 1 x
  have h₀ := H 0
  have h₁ := H 1
  have h₂ := H (-1)
  have h₃ := H 2
  have h₄ := H (-2)
  norm_num [binaryQuarticValue] at h₀ h₁ h₂ h₃ h₄
  ext i
  fin_cases i
  · exact h₀
  · change q 1 = u 1; linarith
  · change q 2 = u 2; linarith
  · change q 3 = u 3; linarith
  · change q 4 = u 4; linarith

theorem depressedQuartic_fourthPower {q : Quartic} (hq : q 0 ≠ 0) (h : IsFourthPowerQuartic q) :
    ∀ i : Fin 5, i ≠ 0 → depressedQuartic q i = 0 := by
  obtain ⟨a, b, c, H⟩ := h
  let v : Quartic := ![c*a^4, 4*c*a^3*b, 6*c*a^2*b^2, 4*c*a*b^3, c*b^4]
  have heq : q = v := quartic_coefficients_unique (fun x y ↦ by
    rw [H]; simp [v, binaryQuarticValue]; ring)
  subst q
  have ha : a ≠ 0 := by intro ha; apply hq; simp [v, ha]
  have hc : c ≠ 0 := by intro hc; apply hq; simp [v, hc]
  intro i hi
  fin_cases i
  · exact (hi rfl).elim
  all_goals simp [depressedQuartic, quarticShear, depressionShear, binaryQuarticValue, v]
    <;> field_simp <;> ring

theorem continuousAt_depressedQuartic {q : Quartic} (h : q 0 ≠ 0) : ContinuousAt depressedQuartic q := by
  have coord (i : Fin 5) : ContinuousAt (fun v : Quartic ↦ v i) q := (continuous_apply i).continuousAt
  have hd : 4 * q 0 ≠ 0 := mul_ne_zero (by norm_num) h
  have hi : ContinuousAt (fun v : Quartic ↦ (4 * v 0)⁻¹) q :=
    (continuousAt_const.mul (coord 0)).inv₀ hd
  apply continuousAt_pi.mpr
  intro i
  fin_cases i <;> simp [depressedQuartic, quarticShear, depressionShear, binaryQuarticValue]
    <;> repeat' first | exact coord _ | exact hi | exact continuousAt_const | exact hd |
      apply ContinuousAt.add | apply ContinuousAt.mul | apply ContinuousAt.neg |
      apply ContinuousAt.pow | apply ContinuousAt.div

/-- The nonfloor test is a continuous closed condition as long as the leading coefficient
is bounded away from zero. The dyadic rounding yields the absolute threshold 1/16. -/
def quarticNonfloorSet : Set Quartic :=
  {q | 1 ≤ q 0 ∧ q 0 ≤ 2 ∧ ‖q‖ ≤ 24 ∧
    (1/16 ≤ |depressedQuartic q 2| ∨ 1/16 ≤ |depressedQuartic q 3| ∨ 1/16 ≤ |depressedQuartic q 4|)}

theorem quarticNonfloorSet_not_fourthPower {q : Quartic} (h : q ∈ quarticNonfloorSet) :
    ¬ IsFourthPowerQuartic q := by
  intro hf
  have H := depressedQuartic_fourthPower (ne_of_gt (zero_lt_one.trans_le h.1)) hf
  rcases h.2.2.2 with hh | hh | hh
  · rw [H 2 (by decide), abs_zero] at hh; norm_num at hh
  · rw [H 3 (by decide), abs_zero] at hh; norm_num at hh
  · rw [H 4 (by decide), abs_zero] at hh; norm_num at hh


theorem quarticNonfloorSet_compact : IsCompact quarticNonfloorSet := by
  apply (isCompact_closedBall (0 : Quartic) 24).of_isClosed_subset _ (fun q hq ↦
    mem_closedBall_zero_iff.mpr hq.2.2.1)
  apply isSeqClosed_iff_isClosed.mp
  intro s q hs hsq
  have coord (i : Fin 5) : Tendsto (fun n ↦ s n i) atTop (𝓝 (q i)) :=
    (continuous_apply i).continuousAt.tendsto.comp hsq
  have h₀ : 1 ≤ q 0 := ge_of_tendsto' (coord 0) fun n ↦ (hs n).1
  have h₁ : q 0 ≤ 2 := le_of_tendsto' (coord 0) fun n ↦ (hs n).2.1
  have hnorm : ‖q‖ ≤ 24 := le_of_tendsto' hsq.norm fun n ↦ (hs n).2.2.1
  let K : Set Quartic := {v | 1/16 ≤ |v 2|} ∪ {v | 1/16 ≤ |v 3|} ∪ {v | 1/16 ≤ |v 4|}
  have hK : IsClosed K := ((isClosed_le continuous_const (continuous_apply 2).abs).union
    (isClosed_le continuous_const (continuous_apply 3).abs)).union
      (isClosed_le continuous_const (continuous_apply 4).abs)
  have hz : q 0 ≠ 0 := ne_of_gt (zero_lt_one.trans_le h₀)
  have H := hK.mem_of_tendsto (continuousAt_depressedQuartic hz |>.tendsto.comp hsq) (Eventually.of_forall
    (fun n ↦ show depressedQuartic (s n) ∈ K by simpa only [K, mem_union, mem_setOf_eq, or_assoc] using (hs n).2.2.2))
  exact ⟨h₀, h₁, hnorm, by simpa only [K, mem_union, mem_setOf_eq, or_assoc] using H⟩

theorem signed_quartic_above_floor {q : Quartic} {A J b : ℝ} (hA : 0 < A) (hJ : 0 < J)
    (hq : q 0 ≠ 0) (hnorm : ‖shearBinQuartic q A J b‖ ≤ 24)
    (h₀ : 1 ≤ shearBinQuartic q A J b 0) (h₁ : shearBinQuartic q A J b 0 ≤ 2)
    (h : A*(J/2)^2 < |depressedQuartic q 2| ∨ A*(J/2)^3 < |depressedQuartic q 3| ∨
      A*(J/2)^4 < |depressedQuartic q 4|) : shearBinQuartic q A J b ∈ quarticNonfloorSet := by
  refine ⟨h₀, h₁, hnorm, ?_⟩
  have H (i : Fin 5) (k : ℕ) (hk : i.val = k) (hle : k ≤ 4)
      (hbig : A*(J/2)^k < |depressedQuartic q i|) :
      1/16 ≤ |depressedQuartic (shearBinQuartic q A J b) i| := by
    rw [depressedQuartic_bin q hA.ne' hJ.ne' hq, abs_div, abs_of_pos (by positivity : 0 < A*J^i.val), hk,
      le_div_iff₀ (by positivity : 0 < A*J^k)]
    have hl : (2 : ℝ)^k ≤ 16 := (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle).trans (by norm_num)
    rw [div_pow] at hbig
    calc 1/16 * (A*J^k) ≤ A*(J^k/2^k) := by
           rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < (2:ℝ)^k)]
           nlinarith only [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ A*J^k)]
         _ ≤ _ := hbig.le
  exact h.imp (H 2 2 rfl (by decide)) (fun h ↦ h.imp (H 3 3 rfl (by decide)) (H 4 4 rfl (by decide)))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
