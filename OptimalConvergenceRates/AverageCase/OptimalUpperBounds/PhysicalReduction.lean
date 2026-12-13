import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StoppingStep
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.InverseSplitChart

/-! Returning a stationary split to physical coordinates. The residual's
new protected radius is proportional to the preceding curvature scale. -/

noncomputable section

open Set Metric Complex
open scoped ComplexOrder
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

variable {n : ℕ} {f : (Fin (n+1) → ℂ) → ℂ} {S R ρ M a : ℝ} {Q : RealRotation (n+1)}

def physicalResidual (b : (Fin n → ℂ) → ℂ) (S : ℝ) (z : Fin n → ℂ) :=
  (S : ℂ)^4 * b (((S⁻¹ : ℝ) : ℂ) • z)

theorem physicalResidual_family (D : StationaryReduction f S R ρ M a Q)
    (hS : 0 < S) (hρ : 0 < ρ) :
    StoppingFamily n (physicalResidual D.residual S) ⟨S*(ρ/2), by positivity⟩ (M/(ρ/2)^4) := by
  have hnorm {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (z : E) (hz : ‖z‖ ≤ S*(ρ/2)) :
      ‖((S⁻¹ : ℝ) : ℂ) • z‖ < ρ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hS.le)]
    calc _ ≤ S⁻¹*(S*(ρ/2)) := mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hS.le)
         _ = ρ/2 := by field_simp
         _ < _ := by linarith
  constructor
  · intro z hz
    have H := D.spec _ (mem_ball_zero_iff.mpr (hnorm z (mem_closedBall_zero_iff.mp hz)))
    exact analyticAt_const.mul (H.2.2.2.2.2.2.1.comp (f := fun z : Fin n → ℂ ↦ ((S⁻¹ : ℝ) : ℂ) • z)
      (by fun_prop))
  · intro z hz
    have H := D.spec _ (mem_ball_zero_iff.mpr (hnorm z (mem_closedBall_zero_iff.mp hz)))
    rw [physicalResidual, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hS.le]
    apply (mul_le_mul_of_nonneg_left H.2.2.2.2.2.2.2.1 (pow_nonneg hS.le 4)).trans_eq
    change S^4*M = M/(ρ/2)^4*(S*(ρ/2))^4
    field_simp
  · intro x hx
    change ‖x‖ ≤ S*(ρ/2) at hx
    let z (i : Fin n) : ℂ := x i
    have hz : ‖z‖ ≤ S*(ρ/2) := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ by
      simpa only [z, Complex.norm_real] using (norm_le_pi_norm x i).trans hx
    have H := D.spec _ (mem_ball_zero_iff.mpr (hnorm z hz))
    change 0 ≤ (S : ℂ)^4 * D.residual (((S⁻¹ : ℝ) : ℂ) • z)
    apply mul_nonneg (by exact_mod_cast pow_nonneg hS.le 4) (H.2.2.2.2.2.2.2.2.1 ?_)
    refine ⟨S⁻¹ • x, ?_⟩
    funext j
    simp [z, Pi.smul_apply, smul_eq_mul]

/-- Pull back the square removed at this stage, leaving the residual in
unscaled physical coordinates for the next stage. -/
def physicalSplitFactor (D : StationaryReduction f S R ρ M a Q) (z : Fin (n+1) → ℂ) :=
  (S : ℂ)^2 * D.factor (((S⁻¹ : ℝ) : ℂ) • splitCoordinates Q z)

theorem physical_split_identity (D : StationaryReduction f S R ρ M a Q) (hS : 0 < S)
    (z : Fin (n+1) → ℂ)
    (hx : ‖(splitCoordinates Q z).1‖ < S*ρ) (ht : ‖(splitCoordinates Q z).2‖ < S*(R/4)) :
    f z = physicalResidual D.residual S (splitCoordinates Q z).1 + physicalSplitFactor D z ^ 2 ∧
    AnalyticAt ℂ (physicalSplitFactor D) z ∧ ‖physicalSplitFactor D z‖^2 ≤ S^4*(2*M) := by
  let c : ℂ := ((S⁻¹ : ℝ) : ℂ)
  have hc : ‖c‖ = S⁻¹ := by simp [c, Real.norm_of_nonneg hS.le]
  have hnorm {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {w : E} {t : ℝ}
      (hw : ‖w‖ < S*t) : c • w ∈ ball 0 t := by
    rw [mem_ball_zero_iff, norm_smul, hc]
    calc _ < S⁻¹*(S*t) := mul_lt_mul_of_pos_left hw (inv_pos.mpr hS)
         _ = _ := by field_simp
  let v := splitCoordinates Q z
  have H := (D.spec (c • v.1) (hnorm hx)).2.2.2.2.2.2.2.2.2 (c • v.2) (hnorm ht)
  have hid : (S : ℂ) • rotatedSplitChart Q (c • v) = z := by
    rw [map_smul,smul_smul,show (S : ℂ)*c = 1 by simp [c,hS.ne'],one_smul,rotatedSplitChart_inverse]
  have hval : normalizedResidual f S (rotatedSplitChart Q (c • v)) = (((S^4)⁻¹:ℝ):ℂ)*f z := by
    rw [normalizedResidual,hid,Complex.real_smul]
  have he := H.2.1
  change normalizedResidual f S (rotatedSplitChart Q (c • v)) =
    D.residual (c • v.1) + D.factor (c • v)^2 at he
  rw [hval] at he
  have hn : (S : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
  refine ⟨?_,analyticAt_const.mul (H.1.comp (f := fun w ↦ c • splitCoordinates Q w)
    ((splitCoordinates Q).analyticAt z |>.const_smul (c := c))), ?_⟩
  · change f z = (S : ℂ)^4 * D.residual (c • v.1) + ((S : ℂ)^2 * D.factor (c • v))^2
    push_cast at he
    field_simp [hn] at he
    linear_combination he
  · change ‖(S : ℂ)^2 * D.factor (c • v)‖^2 ≤ _
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hS.le, mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_left H.2.2.1 (pow_nonneg hS.le 4)

theorem physical_split_real (D : StationaryReduction f S R ρ M a Q) (hS : 0 < S)
    (x : Fin n → ℝ) (t : ℝ) (hx : ((fun i ↦ ((S⁻¹*x i : ℝ) : ℂ))) ∈ ball 0 ρ)
    (ht : (((S⁻¹*t : ℝ) : ℂ)) ∈ ball 0 (R/4)) (z : Fin (n+1) → ℂ)
    (hz : splitCoordinates Q z = ((fun i ↦ (x i : ℂ)), (t : ℂ))) :
    (physicalSplitFactor D z).im = 0 := by
  have H := (D.spec _ hx).2.2.2.2.2.2.2.2.2 _ ht
  have hr := H.2.2.2 ⟨fun i ↦ S⁻¹*x i, rfl⟩ (Complex.ofReal_im _)
  have he : (((S⁻¹ : ℝ) : ℂ) • splitCoordinates Q z) =
      ((fun i ↦ ((S⁻¹*x i : ℝ) : ℂ)), ((S⁻¹*t : ℝ) : ℂ)) := by
    rw [hz]; ext <;> simp [smul_eq_mul]
  rw [physicalSplitFactor,he,← Complex.ofReal_pow,Complex.mul_im,hr]
  simp only [ofReal_im,zero_mul,mul_zero,add_zero]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
