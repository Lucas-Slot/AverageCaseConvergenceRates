import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RotatedSplitChart

/-! Inverse coordinates for the rotated fiber chart, with a bound uniform in
the selected curvature direction. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem complexRotation_inverse {n : ℕ} (Q : RealRotation n) (z : Fin n → ℂ) :
    complexRotation Q.symm (complexRotation Q z) = z := by
  let x (i : Fin n) : ℝ := (z i).re
  let y (i : Fin n) : ℝ := (z i).im
  have h (u : Fin n → ℝ) :
      complexRotation Q.symm (complexRotation Q (fun i ↦ (u i : ℂ))) = fun i ↦ (u i : ℂ) := by
    rw [complexRotation_real, complexRotation_real]
    have hu : realRotationFrame Q.symm (realRotationFrame Q u) = u :=
      congrArg WithLp.ofLp (Q.symm_apply_apply (WithLp.toLp 2 u))
    rw [hu]
  have hz : (fun i ↦ (x i : ℂ)) + I • (fun i ↦ (y i : ℂ)) = z := by
    funext i
    simpa [x, y, smul_eq_mul, mul_comm] using Complex.re_add_im (z i)
  calc
    _ = complexRotation Q.symm (complexRotation Q ((fun i ↦ (x i : ℂ)) + I • (fun i ↦ (y i : ℂ)))) :=
      congrArg (fun u ↦ complexRotation Q.symm (complexRotation Q u)) hz.symm
    _ = _ := by rw [map_add, map_smul, map_add, map_smul, h, h, hz]

theorem packLast_inverse_bound {n : ℕ} (z : Fin (n+1) → ℂ) :
    ‖(packLast n).symm z‖ ≤ ‖z‖ := by
  change max ‖fun i : Fin n ↦ z i.castSucc‖ ‖z (Fin.last n)‖ ≤ _
  exact max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ norm_le_pi_norm z i.castSucc)
    (norm_le_pi_norm z _)

def splitCoordinates {n : ℕ} (Q : RealRotation (n+1)) :
    (Fin (n+1) → ℂ) →L[ℂ] ((Fin n → ℂ) × ℂ) :=
  ((splitFrameScale n : ℂ)⁻¹) • (packLast n).symm.toContinuousLinearMap.comp (complexRotation Q.symm)

theorem splitCoordinates_apply {n : ℕ} (Q : RealRotation (n+1)) (z : Fin (n+1) → ℂ) :
    splitCoordinates Q z = (splitFrameScale n : ℂ)⁻¹ • (packLast n).symm (complexRotation Q.symm z) :=
  rfl

theorem rotatedSplitChart_inverse {n : ℕ} (Q : RealRotation (n+1)) (z : Fin (n+1) → ℂ) :
    rotatedSplitChart Q (splitCoordinates Q z) = z := by
  change (splitFrameScale n : ℂ) • complexRotation Q (packLast n (splitCoordinates Q z)) = z
  rw [splitCoordinates_apply, map_smul, ContinuousLinearEquiv.apply_symm_apply, map_smul, smul_smul]
  have h := complexRotation_inverse Q.symm z
  change complexRotation Q (complexRotation Q.symm z) = z at h
  have hc : (splitFrameScale n : ℂ) ≠ 0 := by
    exact_mod_cast (show 0 < splitFrameScale n by dsimp [splitFrameScale]; positivity).ne'
  rw [mul_inv_cancel₀ hc, one_smul, h]

def splitInverseBound (n : ℕ) : ℝ := 8*((n:ℝ)+1)^2

theorem splitCoordinates_bound {n : ℕ} (Q : RealRotation (n+1)) (z : Fin (n+1) → ℂ) :
    ‖splitCoordinates Q z‖ ≤ splitInverseBound n * ‖z‖ := by
  have hc : 0 < splitFrameScale n := by dsimp [splitFrameScale]; positivity
  rw [splitCoordinates_apply, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc.le]
  apply (mul_le_mul_of_nonneg_left ((packLast_inverse_bound _).trans (complexRotation_bound Q.symm z))
    (inv_nonneg.mpr hc.le)).trans_eq
  simp [splitInverseBound, splitFrameScale]
  ring

theorem splitCoordinates_real {n : ℕ} (Q : RealRotation (n+1)) (z : Fin (n+1) → ℝ) :
    ∃ (x : Fin n → ℝ) (t : ℝ),
      splitCoordinates Q (fun i ↦ (z i : ℂ)) = ((fun i ↦ (x i : ℂ)), (t : ℂ)) := by
  let v := (splitFrameScale n)⁻¹ • realRotationFrame Q.symm z
  use fun i ↦ v i.castSucc, v (Fin.last n)
  rw [splitCoordinates_apply, complexRotation_real]
  apply Prod.ext
  · funext i
    change (splitFrameScale n : ℂ)⁻¹ * _ = (((splitFrameScale n)⁻¹ * _ : ℝ) : ℂ)
    push_cast
    rfl
  · change (splitFrameScale n : ℂ)⁻¹ * _ = (((splitFrameScale n)⁻¹ * _ : ℝ) : ℂ)
    push_cast
    rfl

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
