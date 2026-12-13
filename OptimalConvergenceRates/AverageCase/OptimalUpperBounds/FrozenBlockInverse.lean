import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalTiltMultiplier
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ExactSampledReal

/-! When two witnesses share the physical Taylor frame, their real exact
inverses commute with the physical block change on a uniform smaller disk. -/

noncomputable section
open Set Metric Complex Finset
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem frozen_block_inverse {h d : ℕ} (hd : 1 ≤ 2*d) (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h))
    {a b δ R D : ℝ} (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) (hD : 0 ≤ D)
    (N N' : (HardFlagAxis h → ℝ) ≃ₗ[ℝ] (HardFlagAxis h → ℝ)) (hab : a/b ≤ D)
    (hT : ∀ w, ‖hardBlockChange N N' w‖ ≤ D*‖w‖)
    (x : Fin 2 → ℝ) (w : Fin (1+h) → ℝ) (I I' : (Fin (3+h) → ℂ) → (Fin (3+h) → ℂ)) :
    let E := coordinateFlagFrame (sampledBlockFrame a δ ha.ne' hδ.ne' N)
    let E' := coordinateFlagFrame (sampledBlockFrame b δ hb.ne' hδ.ne' N')
    let T := hardBlockChange N N'
    let z := realSlice (packFlagReal x w)
    let z' := realSlice (packFlagReal ((a/b) • x) (T w))
    let S := max ‖x‖ ‖w‖
    let slots := univ.map (softFlagEmbedding h)
    D*S < R → 8*D*S ≤ R → (∀ i, (I z i).im = 0) → ‖I z‖ ≤ 8*S →
    I z + tiltError d slots p (complexFrame (E.trans U)) (I z) = z →
    (∀ y ∈ ball 0 R, ∀ v ∈ closedBall 0 R, v + tiltError d slots p (complexFrame (E'.trans U)) v = y → v = I' y) →
    ∃ v : Fin 2 → ℝ, I z = realSlice (packFlagReal v w) ∧
      I' z' = realSlice (packFlagReal ((a/b) • v) (T w)) := by
  intro E E' T z z' S slots hSR hsize hreal hnorm he hunique
  obtain ⟨v,u,hu⟩ := packFlagProduct_symm_real (I z) hreal
  have hh : I z = realSlice (packFlagReal v u) := by
    change I z = realSlice (reindexFlag h _)
    rw [←packFlagProduct_real,←hu,ContinuousLinearEquiv.apply_symm_apply]
  have hw : u = w := by
    rw [hh] at he
    exact (packFlagReal_injective ((physical_tilt_multiplier hd p (E.trans U) v u).symm.trans he)).2
  subst u
  rw [hh] at he hnorm
  rw [packFlagReal_norm] at hnorm
  have hchange (v : Fin 2 → ℝ) : ‖realSlice (packFlagReal ((a/b) • v) (T w))‖ ≤ D*max ‖v‖ ‖w‖ := by
    rw [packFlagReal_norm,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos ha hb)]
    exact max_le ((mul_le_mul_of_nonneg_right hab (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (le_max_left ..) hD)) ((hT w).trans (mul_le_mul_of_nonneg_left (le_max_right ..) hD))
  refine ⟨v,hh,(hunique z' (mem_ball_zero_iff.mpr ((hchange x).trans_lt hSR)) _
    (mem_closedBall_zero_iff.mpr ((hchange v).trans ?_)) (exact_block_change hd p U ha.ne' hb.ne' hδ.ne' N N' x v w he)).symm⟩
  have H := mul_le_mul_of_nonneg_left hnorm hD
  linarith only [H, hsize]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
