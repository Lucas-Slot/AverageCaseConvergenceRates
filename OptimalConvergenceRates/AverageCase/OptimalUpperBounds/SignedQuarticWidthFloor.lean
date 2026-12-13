import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedQuarticDyadicBins

/-! The physical floor in the signed quartic width controls the true macro-to-target
ratio at every stop in a dyadic shell. -/

noncomputable section

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def signedWidthFloor (C σ A : ℝ) : ℝ := (C*σ/Real.sqrt A) ^ (3 : ℝ)⁻¹

theorem signedWidthFloor_pos {C σ A : ℝ} (hC : 0 < C) (hσ : 0 < σ) (hA : 0 < A) :
    0 < signedWidthFloor C σ A := Real.rpow_pos_of_pos (by positivity) _

theorem signedWidthFloor_cube {C σ A : ℝ} (hC : 0 ≤ C) (hσ : 0 ≤ σ) (hA : 0 < A) :
    signedWidthFloor C σ A ^ 3 = C*σ/Real.sqrt A := by
  unfold signedWidthFloor
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

theorem signedWidthFloor_shell {C r l a A J : ℝ} (hC : 0 < C) (hr : 0 < r)
    (hl : 0 < l) (hla : l ≤ a) (hal : a ≤ 2*l) (hA : 0 < A) (hJ : 0 < J)
    (hfloor : signedWidthFloor C (r/l) A ≤ J) :
    r/(a*J)/(Real.sqrt A*J^2) ≤ 1/C ∧
      (J/2 < signedWidthFloor C (r/l) A → 1/(16*C) < r/(a*J)/(Real.sqrt A*J^2)) := by
  let L := signedWidthFloor C (r/l) A
  have ha := hl.trans_le hla
  have hα := Real.sqrt_pos.mpr hA
  have hL : 0 < L := signedWidthFloor_pos hC (by positivity) hA
  have H := pow_le_pow_left₀ hL.le hfloor 3
  rw [signedWidthFloor_cube hC.le (by positivity) hA] at H
  have hLJ := (div_le_iff₀ hα).mp H
  have hCB : C*(r/l)*l ≤ (J^3*Real.sqrt A)*a := mul_le_mul hLJ hla hl.le (by positivity)
  constructor
  · field_simp [ha.ne', hJ.ne', hα.ne', hC.ne']
    field_simp [hl.ne'] at hCB
    nlinarith only [hCB]
  intro hff
  have ht := pow_lt_pow_left₀ hff (by positivity : 0 ≤ J/2) (by decide : 3 ≠ 0)
  rw [signedWidthFloor_cube hC.le (by positivity) hA] at ht
  have hh := (lt_div_iff₀ hα).mp ht
  have hh' : (J/2)^3*Real.sqrt A*a ≤ (J/2)^3*Real.sqrt A*(2*l) :=
    mul_le_mul_of_nonneg_left hal (by positivity)
  have hh'' := mul_lt_mul_of_pos_right hh (show 0 < 2*l by positivity)
  field_simp [hl.ne'] at hh''
  field_simp [ha.ne', hJ.ne', hα.ne', hC.ne']
  nlinarith only [hh', hh'']

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
