import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledHardPlane
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampleDomainBounds

/-! Block rescaling in the actual sampled frame. The two tilt coordinates
are scaled by the same number, while the hard block uses the inverse of
the sampled hard matrix in its physical curvature metric. -/

noncomputable section
open Set Metric Finset Matrix
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def sampledBlockFrame {h : ℕ} (a δ : ℝ) (ha : a ≠ 0) (hδ : δ ≠ 0)
    (J : (HardFlagAxis h → ℝ) ≃ₗ[ℝ] (HardFlagAxis h → ℝ)) :
    (FlagAxis h → ℝ) ≃ₗ[ℝ] (FlagAxis h → ℝ) :=
  let e := LinearEquiv.sumArrowLequivProdArrow (Fin 2) (HardFlagAxis h) ℝ ℝ
  let L : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) := LinearEquiv.smulOfUnit (Units.mk0 (δ * a) (mul_ne_zero hδ ha))
  let H : (HardFlagAxis h → ℝ) ≃ₗ[ℝ] (HardFlagAxis h → ℝ) := LinearEquiv.smulOfUnit (Units.mk0 δ hδ)
  (e.trans (L.prodCongr (J.trans H))).trans e.symm

theorem sampledBlockFrame_soft {h : ℕ} {a δ : ℝ} (ha : a ≠ 0) (hδ : δ ≠ 0)
    (J : (HardFlagAxis h → ℝ) ≃ₗ[ℝ] (HardFlagAxis h → ℝ)) (v : FlagAxis h → ℝ) (i : Fin 2) :
    sampledBlockFrame a δ ha hδ J v (.inl i) = (δ * a) * v (.inl i) := rfl

theorem sampledBlockFrame_hard {h : ℕ} {a δ : ℝ} (ha : a ≠ 0) (hδ : δ ≠ 0)
    (J : (HardFlagAxis h → ℝ) ≃ₗ[ℝ] (HardFlagAxis h → ℝ)) (v : FlagAxis h → ℝ) (i : HardFlagAxis h) :
    sampledBlockFrame a δ ha hδ J v (.inr i) = δ * J (fun j ↦ v (.inr j)) i := rfl

theorem sampledBlockFrame_bound {h : ℕ} {a δ D : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hD : 1 ≤ D) (J : (HardFlagAxis h → ℝ) ≃ₗ[ℝ] (HardFlagAxis h → ℝ))
    (hJ : ∀ v, ‖J v‖ ≤ 4 * D * a * ‖v‖) (v : FlagAxis h → ℝ) :
    ‖sampledBlockFrame a δ ha.ne' hδ.ne' J v‖ ≤ δ * (4 * D * a) * ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  cases i with
  | inl i =>
    rw [sampledBlockFrame_soft,Real.norm_eq_abs,abs_mul,abs_of_pos (mul_pos hδ ha)]
    have hh : δ * a ≤ δ * (4 * D * a) := mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left ha.le (by linarith)) hδ.le
    exact mul_le_mul hh (norm_le_pi_norm v _) (abs_nonneg _) (by positivity)
  | inr i =>
    rw [sampledBlockFrame_hard,Real.norm_eq_abs,abs_mul,abs_of_pos hδ]
    let w (j : HardFlagAxis h) := v (.inr j)
    have hw : ‖w‖ ≤ ‖v‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ norm_le_pi_norm v (.inr j)
    have hj := (norm_le_pi_norm (J w) i).trans ((hJ _).trans (mul_le_mul_of_nonneg_left hw (by positivity)))
    exact (mul_le_mul_of_nonneg_left hj hδ.le).trans_eq (mul_assoc ..).symm

theorem sampled_block_expansion {h : ℕ} {a δ : ℝ} (ha : a ≠ 0) (hδ : δ ≠ 0)
    (u : PhysicalFlagSample h) (K : (FlagAxis h → ℝ) ≃ₗ[ℝ] (FlagAxis h → ℝ))
    (hK : ∀ j, K (Pi.single j 1) = (1/2 : ℝ) • Pi.single j 1 + u (some j))
    (J : (HardFlagAxis h → ℝ) ≃ₗ[ℝ] (HardFlagAxis h → ℝ)) (v : FlagAxis h → ℝ) (i : FlagAxis h) :
    K (sampledBlockFrame a δ ha hδ J v) i =
      δ * a * (∑ j : Fin 2, K (Pi.single (.inl j) 1) i * v (.inl j)) +
      δ * (sampledHardMatrix u).mulVec (J (fun j ↦ v (.inr j))) i := by
  let z := sampledBlockFrame a δ ha hδ J v
  have he : z = ∑ j : FlagAxis h, z j • Pi.single j (1 : ℝ) := by
    ext1 j
    simp [Finset.sum_apply,Pi.single_apply]
  calc K z i = ∑ j : FlagAxis h, z j * K (Pi.single j 1) i := by
         conv_lhs => rw [he,map_sum]
         simp [Finset.sum_apply]
       _ = _ := by
         rw [Fintype.sum_sum_type,Finset.mul_sum,Matrix.mulVec,dotProduct,Finset.mul_sum]
         apply congrArg₂ (· + ·)
         · apply sum_congr rfl
           intro j _
           rw [show z (.inl j) = _ from sampledBlockFrame_soft ha hδ J v j]
           ring
         · apply sum_congr rfl
           intro j _
           rw [show z (.inr j) = _ from sampledBlockFrame_hard ha hδ J v j,hK]
           by_cases hi : i = Sum.inr j
           · subst i
             simp [sampledHardMatrix,smul_eq_mul]
             ring
           · simp [sampledHardMatrix,Pi.single_apply,hi,Ne.symm hi,smul_eq_mul]
             ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
