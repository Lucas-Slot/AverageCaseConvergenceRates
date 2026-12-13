import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealSplitCoordinates
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.LinearAlgebra.Transvection.Basic

/-! Extending an adapted volume-one frame by the true tangent shear and the
newly eliminated axis. The determinant is independent of the graph slope. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem realRotationFrame_bound {n : ℕ} (Q : RealRotation n) (x : Fin n → ℝ) :
    ‖realRotationFrame Q x‖ ≤ (n:ℝ)*‖x‖ := by
  have H := complexRotation_bound Q (realSlice x)
  rw [show complexRotation Q (realSlice x) = realSlice (realRotationFrame Q x) from complexRotation_real ..,
    norm_realSlice_eq,norm_realSlice_eq] at H
  exact H

theorem realRotationFrame_det {n : ℕ} (Q : RealRotation n) :
    |(realRotationFrame Q).toLinearMap.det| = 1 := by
  let e := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  have he := LinearMap.det_conj Q.toLinearEquiv.toLinearMap e
  change |LinearMap.det (e.toLinearMap ∘ₗ Q.toLinearEquiv.toLinearMap ∘ₗ e.symm.toLinearMap)| = _
  rw [he,← LinearMap.normDet_eq_abs_det]
  exact Q.toLinearIsometry.normDet_eq_one

theorem packHardFirst_norm {n : ℕ} (p : ℝ × (Fin n → ℝ)) : ‖packHardFirst n p‖ = ‖p‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    exact Fin.lastCases (by simpa [packHardFirst,Prod.norm_def] using (le_max_left ‖p.1‖ ‖p.2‖))
      (fun j ↦ by simpa [packHardFirst,Prod.norm_def] using
        (norm_le_pi_norm p.2 j).trans (le_max_right ‖p.1‖ ‖p.2‖)) i
  · change max ‖p.1‖ ‖p.2‖ ≤ _
    apply max_le
    · simpa [packHardFirst] using (norm_le_pi_norm (packHardFirst n p) (Fin.last n))
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro i
      simpa [packHardFirst] using (norm_le_pi_norm (packHardFirst n p) i.castSucc)

def tangentShear {n : ℕ} (A : (Fin n → ℝ) →L[ℝ] ℝ) : (ℝ × (Fin n → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin n → ℝ)) :=
  LinearEquiv.transvection (f := A.toLinearMap.comp (LinearMap.snd ℝ _ _)) (v := (1,0)) (by simp)

theorem tangentShear_apply {n : ℕ} (A : (Fin n → ℝ) →L[ℝ] ℝ) (p : ℝ × (Fin n → ℝ)) :
    tangentShear A p = (p.1+A p.2,p.2) := by
  change p + (A p.2) • ((1 : ℝ), (0 : Fin n → ℝ)) = _
  rcases p with ⟨t,x⟩
  simp [Prod.smul_mk,Prod.mk_add_mk]

theorem tangentShear_symm_apply {n : ℕ} (A : (Fin n → ℝ) →L[ℝ] ℝ) (p : ℝ × (Fin n → ℝ)) :
    (tangentShear A).symm p = (p.1-A p.2,p.2) := by
  apply (tangentShear A).injective
  simp [tangentShear_apply]

theorem tangentShear_det {n : ℕ} (A : (Fin n → ℝ) →L[ℝ] ℝ) :
    (tangentShear A).toLinearMap.det=1 := by
  simp [tangentShear,LinearMap.transvection.det]

def extendedFlagFrame {n : ℕ} (Q : RealRotation (n+1)) (W : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (A : (Fin n → ℝ) →L[ℝ] ℝ) : (Fin (n+1) → ℝ) ≃ₗ[ℝ] (Fin (n+1) → ℝ) :=
  (((packHardFirst n).symm.trans (((LinearEquiv.refl ℝ ℝ).prodCongr W).trans (tangentShear A))).trans
    (packHardFirst n)).trans (realRotationFrame Q)

theorem extendedFlagFrame_pack {n : ℕ} (Q : RealRotation (n+1)) (W : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (A : (Fin n → ℝ) →L[ℝ] ℝ) (t : ℝ) (x : Fin n → ℝ) :
    extendedFlagFrame Q W A (packHardFirst n (t,x)) =
      realRotationFrame Q (packHardFirst n (t+A (W x),W x)) := by
  simp [extendedFlagFrame,tangentShear_apply]

theorem extendedFlagFrame_det {n : ℕ} (Q : RealRotation (n+1)) (W : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (A : (Fin n → ℝ) →L[ℝ] ℝ) (hw : |W.toLinearMap.det| = 1) :
    |(extendedFlagFrame Q W A).toLinearMap.det| = 1 := by
  let P := (LinearEquiv.refl ℝ ℝ).prodCongr W
  let e := packHardFirst n
  let V := P.trans (tangentShear A)
  change |LinearMap.det ((realRotationFrame Q).toLinearMap ∘ₗ (e.toLinearMap ∘ₗ V.toLinearMap ∘ₗ e.symm.toLinearMap))|=1
  rw [LinearMap.det_comp,abs_mul,realRotationFrame_det,one_mul,LinearMap.det_conj]
  change |LinearMap.det ((tangentShear A).toLinearMap ∘ₗ (LinearMap.id.prodMap W.toLinearMap))|=1
  rw [LinearMap.det_comp,tangentShear_det,one_mul,LinearMap.det_prodMap,LinearMap.det_id,one_mul,hw]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
