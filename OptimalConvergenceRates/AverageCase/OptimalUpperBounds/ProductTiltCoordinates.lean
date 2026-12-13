import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FlagProductCoordinates
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FrozenTiltValues

/-! The exact tilt inverse in the soft-hard product chart. Packing
the sampled coordinates preserves the norm and the real subspace. -/

noncomputable section
open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def packSoftHard (k : ℕ) : ((Fin 2 → ℂ) × (Fin k → ℂ)) ≃L[ℂ] (Fin (2+k) → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun p ↦ Fin.addCases p.1 p.2
    invFun := fun z ↦ (softProjection k z, hardProjection k z)
    left_inv := fun p ↦ by
      apply Prod.ext <;> ext1 i <;> simp [softProjection,hardProjection]
    right_inv := fun z ↦ funext (Fin.addCases (fun i ↦ by simp [softProjection]) (fun i ↦ by simp [hardProjection]))
    map_add' := fun p q ↦ funext (Fin.addCases (fun i ↦ by simp) (fun i ↦ by simp))
    map_smul' := fun a p ↦ funext (Fin.addCases (fun i ↦ by simp) (fun i ↦ by simp)) }

theorem packSoftHard_soft {k : ℕ} (z : (Fin 2 → ℂ) × (Fin k → ℂ)) (i : Fin 2) :
    packSoftHard k z (Fin.castAdd k i) = z.1 i := by simp [packSoftHard]
theorem packSoftHard_hard {k : ℕ} (z : (Fin 2 → ℂ) × (Fin k → ℂ)) (i : Fin k) :
    packSoftHard k z (Fin.natAdd 2 i) = z.2 i := by simp [packSoftHard]

theorem norm_packSoftHard {k : ℕ} (z : (Fin 2 → ℂ) × (Fin k → ℂ)) : ‖packSoftHard k z‖ = ‖z‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    exact Fin.addCases (fun i ↦ (packSoftHard_soft z i) ▸ (norm_le_pi_norm z.1 i).trans (le_max_left ..))
      (fun i ↦ (packSoftHard_hard z i) ▸ (norm_le_pi_norm z.2 i).trans (le_max_right ..))
  · rw [Prod.norm_def]
    apply max_le <;> apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    · intro i
      rw [← packSoftHard_soft z i]
      exact norm_le_pi_norm _ _
    · intro i
      rw [← packSoftHard_hard z i]
      exact norm_le_pi_norm _ _

def packFlagProduct (h : ℕ) :
    ((Fin 2 → ℂ) × (Fin (1+h) → ℂ)) ≃L[ℂ] (Fin (3+h) → ℂ) :=
  (packSoftHard (1+h)).trans (castCoordinates (flagProductSize h).symm)

theorem norm_packFlagProduct {h : ℕ} (v : (Fin 2 → ℂ) × (Fin (1+h) → ℂ)) :
    ‖packFlagProduct h v‖ = ‖v‖ :=
  (norm_castCoordinates (flagProductSize h).symm _).trans (norm_packSoftHard _)

theorem packFlagProduct_axes {h : ℕ} (z : (Fin 2 → ℂ) × (Fin (1+h) → ℂ)) :
    (∀ i : Fin 2, packFlagProduct h z (flagAxisEquiv h (.inl i)) = z.1 i) ∧
    ∀ i : HardFlagAxis h, packFlagProduct h z (flagAxisEquiv h (.inr i)) = z.2 (hardFlagIndex h i) := by
  constructor <;> intro i
  · change castCoordinates _ _ _ = _
    rw [← flagProduct_soft,castCoordinates_apply,Fin.cast_cast,Fin.cast_refl]
    exact packSoftHard_soft z i
  · change castCoordinates _ _ _ = _
    rw [← flagProduct_hard,castCoordinates_apply,Fin.cast_cast,Fin.cast_refl]
    exact packSoftHard_hard z (hardFlagIndex h i)

theorem isometry_flat_chart {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E ≃L[ℂ] F) (hn : ∀ z, ‖L z‖ = ‖z‖)
    {I : F → F} {R C : ℝ} (hI : AnalyticOnNhd ℂ I (ball 0 R))
    (hIb : ∀ z ∈ ball 0 R, ‖I z‖ ≤ 8*‖z‖ ∧ ‖I z-z‖ ≤ C*‖z‖^5) :
    let T (v : E) := L.symm (I (L v))
    AnalyticOnNhd ℂ T (ball 0 R) ∧ ∀ z ∈ ball 0 R, ‖T z‖ ≤ 8*‖z‖ ∧ ‖T z-z‖ ≤ C*‖z‖^5 := by
  intro T
  have hm (v : E) (hv : v ∈ ball 0 R) : L v ∈ ball 0 R :=
    mem_ball_zero_iff.mpr ((hn v).trans_lt (mem_ball_zero_iff.mp hv))
  refine ⟨fun z hz ↦ (L.symm.analyticAt _).comp ((hI _ (hm z hz)).comp (L.analyticAt _)), ?_⟩
  intro z hz
  have h := hIb _ (hm z hz)
  rw [hn] at h
  have he : L (T z) = I (L z) := L.apply_symm_apply _
  rw [← hn (T z), ← hn (T z-z),map_sub,he]
  exact h

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
