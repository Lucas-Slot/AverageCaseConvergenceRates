import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StationaryFlagIncidence

/-! The terminal planar radius and its physical shell scale are comparable
uniformly through every chain of reductions in the fixed ambient dimension. -/

noncomputable section

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem ReachesStoppedResidual.threshold_lower {n k : ℕ} {P : StoppingInput n} {T : StoppingInput k}
    {c B : ℝ} (tail : ReachesStoppedResidual c B P T) (hc : 0 < c) :
    (min 1 (c/4))^n*P.r ≤ T.r := by
  let d := min 1 (c/4)
  have hd : 0 < d := lt_min zero_lt_one (by positivity)
  have hd' : d ≤ 1 := min_le_left ..
  induction tail with
  | stop P hn hj => exact mul_le_of_le_one_left P.threshold_pos.le (pow_le_one₀ hd.le hd')
  | @step n k P U T l hl tail ih =>
    apply le_trans _ ih
    rw [pow_succ,l.child_threshold,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hd.le _)
    apply mul_le_mul_of_nonneg_right _ P.threshold_pos.le
    exact (min_le_right ..).trans (by linarith [hl.1])

def planarShellScale {n : ℕ} (P : StoppingInput n) (T : StoppingInput 2) (c : ℝ) :=
  max P.r (min 1 ((2/c)*(T.L:ℝ)))

theorem planarShellScale_bounds {n : ℕ} {P : StoppingInput n} {T : StoppingInput 2}
    {c B : ℝ} (tail : ReachesStoppedResidual c B P T) (hc : 0 < c) :
    let a := planarShellScale P T c
    let D := max (((min 1 (c/4))^n)⁻¹) (2/c)
    P.r ≤ a ∧ a ≤ 1 ∧ a ≤ D*(T.L:ℝ) ∧ min 1 ((2/c)*(T.L:ℝ)) ≤ a ∧
      T.r^5/(T.L:ℝ) ≤ D*P.r^5/a := by
  intro a D
  have hd : 0 < min 1 (c/4) := lt_min zero_lt_one (by positivity)
  have hpos : 0 < (min 1 (c/4))^n := pow_pos hd _
  have hT : 0 < (T.L:ℝ) := T.radius_pos
  have ha₁ : P.r ≤ a := le_max_left ..
  have ha' := P.threshold_pos.trans_le ha₁
  have hD : 0 ≤ D := (inv_nonneg.mpr hpos.le).trans (le_max_left ..)
  have hL : P.r ≤ ((min 1 (c/4))^n)⁻¹*(T.L:ℝ) := by
    rw [← div_eq_inv_mul]
    apply (le_div_iff₀ hpos).mpr
    rw [mul_comm]
    exact (tail.threshold_lower hc).trans (by linarith [T.threshold_le])
  have haL : a ≤ D*(T.L:ℝ) := max_le
    (hL.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hT.le))
    ((min_le_right ..).trans (mul_le_mul_of_nonneg_right (le_max_right ..) hT.le))
  refine ⟨ha₁,max_le (by linarith [P.threshold_le,P.radius_le]) (min_le_left ..),haL,le_max_right ..,?_⟩
  apply (div_le_div_iff₀ hT ha').mpr
  calc T.r^5*a ≤ P.r^5*(D*(T.L:ℝ)) := mul_le_mul (pow_le_pow_left₀ T.threshold_pos.le tail.terminal.2.2.1 5)
          haL ha'.le (pow_nonneg P.threshold_pos.le _)
       _ = _ := by ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
