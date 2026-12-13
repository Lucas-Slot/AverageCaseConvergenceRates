import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TangentFlagFrame
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ProtectedSplitPoint

/-! Uniform conditioning of the tangent frame above each point of the protected child disk. -/

noncomputable section

open Set Metric
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem tangentShear_bounds {n : ℕ} (A : (Fin n → ℝ) →L[ℝ] ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hA : ∀ x, ‖A x‖ ≤ a * ‖x‖) (p : ℝ × (Fin n → ℝ)) :
    ‖tangentShear A p‖ ≤ (1+a) * ‖p‖ ∧ ‖(tangentShear A).symm p‖ ≤ (1+a) * ‖p‖ := by
  have ht : ‖p.1‖ ≤ ‖p‖ := le_max_left ..
  have hx : ‖p.2‖ ≤ ‖p‖ := le_max_right ..
  have hAx := (hA p.2).trans (mul_le_mul_of_nonneg_left hx ha)
  have hy : ‖p.2‖ ≤ (1+a) * ‖p‖ := by nlinarith [mul_nonneg ha (norm_nonneg p)]
  rw [tangentShear_apply,tangentShear_symm_apply]
  exact ⟨max_le ((norm_add_le ..).trans (by linarith)) hy,
    max_le ((norm_sub_le ..).trans (by linarith)) hy⟩

theorem extendedFlagFrame_bounds {n : ℕ} (Q : RealRotation (n+1))
    (W : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) (A : (Fin n → ℝ) →L[ℝ] ℝ)
    {K a : ℝ} (hK : 1 ≤ K) (ha : 0 ≤ a) (hA : ∀ x, ‖A x‖ ≤ a * ‖x‖)
    (hW : ∀ x, ‖W x‖ ≤ K*‖x‖) (hV : ∀ x, ‖W.symm x‖ ≤ K*‖x‖) (z : Fin (n+1) → ℝ) :
    let D := ((n:ℝ)+1)*(1+a)*K
    ‖extendedFlagFrame Q W A z‖ ≤ D*‖z‖ ∧ ‖(extendedFlagFrame Q W A).symm z‖ ≤ D*‖z‖ := by
  intro D
  let e := packHardFirst n
  let V := (LinearEquiv.refl ℝ ℝ).prodCongr W
  have hk : 0 ≤ K := by linarith
  have he (v : Fin (n+1) → ℝ) : ‖e.symm v‖ = ‖v‖ := by
    simpa only [e,LinearEquiv.apply_symm_apply] using (packHardFirst_norm ((packHardFirst n).symm v)).symm
  have hp (f : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) (hf : ∀ x, ‖f x‖ ≤ K*‖x‖) (p : ℝ × (Fin n → ℝ)) :
      ‖(p.1,f p.2)‖ ≤ K*‖p‖ := max_le
    ((le_max_left ‖p.1‖ ‖p.2‖).trans (le_mul_of_one_le_left (norm_nonneg p) hK))
    ((hf p.2).trans (mul_le_mul_of_nonneg_left (le_max_right ..) hk))
  have hrot (v) : ‖(realRotationFrame Q).symm v‖ ≤ ((n:ℝ)+1)*‖v‖ := by
    simpa [realRotationFrame] using realRotationFrame_bound Q.symm v
  constructor
  · change ‖realRotationFrame Q (e (tangentShear A (V (e.symm z))))‖ ≤ _
    apply (realRotationFrame_bound ..).trans
    rw [packHardFirst_norm,Nat.cast_add,Nat.cast_one]
    have h := (tangentShear_bounds A ha hA (V (e.symm z))).1
    have hh := hp W hW (e.symm z)
    change ‖V (e.symm z)‖ ≤ K*‖e.symm z‖ at hh
    rw [he] at hh
    calc _ ≤ ((n:ℝ)+1)*((1+a)*(K*‖z‖)) := by gcongr; exact h.trans (by gcongr)
         _ = _ := by dsimp [D]; ring
  · let v := (realRotationFrame Q).symm z
    let s := (tangentShear A).symm (e.symm v)
    change ‖e (V.symm s)‖ ≤ _
    rw [packHardFirst_norm]
    have h := (tangentShear_bounds A ha hA (e.symm v)).2
    rw [he] at h
    have hh := hp W.symm hV s
    apply hh.trans
    have hs : ‖s‖ ≤ (1+a)*(((n:ℝ)+1)*‖z‖) := h.trans (mul_le_mul_of_nonneg_left (hrot z) (by linarith))
    calc _ ≤ K*((1+a)*(((n:ℝ)+1)*‖z‖)) := mul_le_mul_of_nonneg_left hs hk
         _ = _ := by dsimp [D]; ring

theorem ReductionLink.graph_norm_bound {n : ℕ} {P : StoppingInput (n+1)} {T : StoppingInput n}
    (l : ReductionLink P T) {c B : ℝ} (hl : l.controlled c B) (hc : 0 < c)
    {x : Fin n → ℝ} (hx : ‖x‖ ≤ (T.L:ℝ)) (v : Fin n → ℝ) :
    ‖fderiv ℝ (linkGraph l) x v‖ ≤ (2/c)*‖v‖ := by
  apply ContinuousLinearMap.le_of_opNorm_le
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro w hw
  apply linkGraph_slope l hl hc _ w hw.le
  rw [l.child_radius] at hx
  linarith

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
