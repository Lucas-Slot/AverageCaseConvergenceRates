import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.MovingAngularMinimum
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.CubicHermiteCoordinates

/-! The mixed cubic in the frame of a moving shallow direction. Its
difference from the fixed transverse coefficient has a small Lipschitz
constant when the quartic varies slowly with the center. -/

noncomputable section
open Set Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def mixedCubicTiltCoeff (c : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![-3*c 0+2*c 2,-2*c 1+3*c 3,-c 2]

def mixedCubicTilt (c : Fin 4 → ℝ) (s : ℝ) :=
  ∑ i : Fin 3, mixedCubicTiltCoeff c i*s^(i.val+1)

def mixedCubicAtSlope (c : Fin 4 → ℝ) (s : ℝ) := c 1+mixedCubicTilt c s

theorem mixedCubicAtSlope_deriv (c : Fin 4 → ℝ) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ binaryCubicValue c (1-t*s) (s+t)) (mixedCubicAtSlope c s) 0 := by
  have H := (cubicHermiteMatrix_values c 1 s 0 0).2.1
  convert H using 1
  · simp
  · simp [cubicHermiteMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,mixedCubicAtSlope,
      mixedCubicTilt,mixedCubicTiltCoeff]
    ring

private theorem mixedCubicTiltCoeff_bound (c : Fin 4 → ℝ) (i : Fin 3) : |mixedCubicTiltCoeff c i| ≤ 5*‖c‖ := by
  have H (j : Fin 4) : |c j| ≤ ‖c‖ := norm_le_pi_norm c j
  fin_cases i
  · change |-3*c 0+2*c 2| ≤ _
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    norm_num
    linarith only [H 0,H 2]
  · change |-2*c 1+3*c 3| ≤ _
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    norm_num
    linarith only [H 1,H 3]
  · change |-c 2| ≤ _
    rw [abs_neg]
    linarith only [H 2,norm_nonneg c]

theorem mixedCubicTilt_bound (c : Fin 4 → ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    |mixedCubicTilt c s| ≤ 15*‖c‖*|s| := by
  apply (abs_sum_le_sum_abs ..).trans
  calc _ ≤ ∑ _i : Fin 3, 5*‖c‖*|s| := by
            apply sum_le_sum
            intro i _
            rw [abs_mul,abs_pow]
            apply mul_le_mul (mixedCubicTiltCoeff_bound c i) _ (by positivity) (by positivity)
            simpa only [pow_one] using pow_le_pow_of_le_one (abs_nonneg s) hs (Nat.le_add_left 1 i.val)
       _ = _ := by simp; ring

theorem mixedCubicTilt_lipschitz (c c' : Fin 4 → ℝ) {s s' : ℝ} (hs : |s| ≤ 1) (hs' : |s'| ≤ 1) :
    |mixedCubicTilt c' s'-mixedCubicTilt c s| ≤ 15*‖c'-c‖*|s'|+45*‖c‖*|s'-s| := by
  have he (i : Fin 3) : mixedCubicTiltCoeff (c'-c) i = mixedCubicTiltCoeff c' i-mixedCubicTiltCoeff c i := by
    fin_cases i <;> simp [mixedCubicTiltCoeff] <;> ring
  have he' : mixedCubicTilt c' s'-mixedCubicTilt c s =
      mixedCubicTilt (c'-c) s'+∑ i : Fin 3, mixedCubicTiltCoeff c i*(s'^(i.val+1)-s^(i.val+1)) := by
    simp only [mixedCubicTilt,he,←sum_add_distrib,←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [he']
  apply (abs_add_le ..).trans
  apply add_le_add (mixedCubicTilt_bound _ hs') ((abs_sum_le_sum_abs ..).trans _)
  calc _ ≤ ∑ _i : Fin 3, 5*‖c‖*(|s'-s| * 3) := by
            apply sum_le_sum
            intro i _
            rw [abs_mul]
            apply mul_le_mul (mixedCubicTiltCoeff_bound c i) _ (abs_nonneg _) (by positivity)
            have H := abs_pow_sub_pow_le (a := s') (b := s) (n := i.val+1)
            apply H.trans
            have hi : ((i.val+1 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (show i.val+1 ≤ 3 by omega)
            apply (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (le_max_of_le_left (abs_nonneg _))
              (max_le hs' hs))).trans (mul_le_mul_of_nonneg_left hi (abs_nonneg _))
       _ = _ := by simp; ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
