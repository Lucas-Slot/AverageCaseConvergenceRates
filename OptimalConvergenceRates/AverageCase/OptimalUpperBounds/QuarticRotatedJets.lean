import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StationaryBlockPullback
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-! The two soft coordinates undergo a fixed linear change and all coordinates are
contracted by one half. Multiplying the objective by four preserves its hard Hessian. -/

noncomputable section

open Set Metric Complex
open OptimalConvergenceRates.AverageCase.Kostlan

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private abbrev Block (k : ℕ) := (Fin 2 → ℂ) × (Fin k → ℂ)

def quarticSplitEquiv (k : ℕ) (T : ChartFrame 2) : Block k ≃L[ℂ] Block k where
  toLinearMap := ((1 / 2 : ℂ) • softFrameMap k T).toLinearMap
  invFun := (2 : ℂ) • softFrameMap k T.symm
  left_inv z := by
    apply Prod.ext
    · change (2 : ℂ) • complexFrame T.symm ((1 / 2 : ℂ) • complexFrame T z.1) = z.1
      rw [map_smul, smul_smul, complexFrame_symm_apply]
      norm_num
    · change (2 : ℂ) • ((1 / 2 : ℂ) • z.2) = z.2
      rw [smul_smul]
      norm_num
  right_inv z := by
    apply Prod.ext
    · change (1 / 2 : ℂ) • complexFrame T ((2 : ℂ) • complexFrame T.symm z.1) = z.1
      rw [map_smul, smul_smul, show complexFrame T (complexFrame T.symm z.1) = z.1 from
        complexFrame_symm_apply T.symm _]
      norm_num
    · change (1 / 2 : ℂ) • ((2 : ℂ) • z.2) = z.2
      rw [smul_smul]
      norm_num
  continuous_toFun := ((1 / 2 : ℂ) • softFrameMap k T).continuous
  continuous_invFun := ((2 : ℂ) • softFrameMap k T.symm).continuous

def rotatedQuarticObjective {k : ℕ} (T : ChartFrame 2) (f : Block k → ℂ) (z : Block k) :=
  4 * f (quarticSplitEquiv k T z)

theorem rotated_quartic_gradient {k : ℕ} (T : ChartFrame 2) (f : Block k → ℂ) (z : Block k) :
    fiberGradient (rotatedQuarticObjective T f) z = (2 : ℂ) • fiberGradient f (quarticSplitEquiv k T z) := by
  let L := quarticSplitEquiv k T
  have H : fderiv ℂ (rotatedQuarticObjective T f) z =
      (4 : ℂ) • (fderiv ℂ f (L z)).comp L.toContinuousLinearMap := by
    change fderiv ℂ ((4 : ℂ) • (f ∘ L)) z = _
    rw [fderiv_const_smul_field]
    change (4 : ℂ) • fderiv ℂ (f ∘ L) z = _
    rw [L.comp_right_fderiv]
  ext i
  change fderiv ℂ (rotatedQuarticObjective T f) z (0, Pi.single i 1) = 2 * fderiv ℂ f (L z) (0, Pi.single i 1)
  rw [H]
  have hv : L (0, Pi.single i 1) = (1 / 2 : ℂ) • (0, Pi.single i 1) := by
    apply Prod.ext
    · change (1 / 2 : ℂ) • complexFrame T 0 = (1 / 2 : ℂ) • 0
      rw [map_zero]
    · rfl
  change 4 * fderiv ℂ f (L z) (L (0, Pi.single i 1)) = _
  rw [hv, map_smul, smul_eq_mul]
  ring

theorem rotated_quartic_second {k : ℕ} (T : ChartFrame 2) {f : Block k → ℂ} (hf : AnalyticAt ℂ f 0)
    (u v : Block k) :
    fderiv ℂ (fderiv ℂ (rotatedQuarticObjective T f)) 0 u v =
      (fderiv ℂ (fderiv ℂ f) 0 (complexFrame T u.1, u.2)) (complexFrame T v.1, v.2) := by
  let L := quarticSplitEquiv k T
  have hL : AnalyticAt ℂ (f ∘ L) 0 := (show AnalyticAt ℂ f (L 0) by simpa using hf).comp
    (L.toContinuousLinearMap.analyticAt 0)
  have he := L.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (Set.mem_univ (L 0)) 2
  simp only [preimage_univ, iteratedFDerivWithin_univ, map_zero] at he
  let m : Fin 2 → Block k := ![u, v]
  have hD : iteratedFDeriv ℂ 2 (rotatedQuarticObjective T f) 0 m =
      (4 : ℂ) * iteratedFDeriv ℂ 2 f 0 (fun i ↦ L (m i)) := by
    change iteratedFDeriv ℂ 2 ((4 : ℂ) • (f ∘ L)) 0 m = _
    rw [iteratedFDeriv_const_smul_apply hL.contDiffAt, he]
    rfl
  simp only [iteratedFDeriv_two_apply, m, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hD
  rw [hD]
  change 4 * (fderiv ℂ (fderiv ℂ f) 0 ((1 / 2 : ℂ) • (complexFrame T u.1, u.2)))
    ((1 / 2 : ℂ) • (complexFrame T v.1, v.2)) = _
  simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem rotated_quartic_hessian {k : ℕ} (T : ChartFrame 2) {f : Block k → ℂ}
    (hf : AnalyticAt ℂ f 0) : fiberHessian (rotatedQuarticObjective T f) 0 = fiberHessian f 0 := by
  ext1 u
  ext1 v
  simpa [fiberHessian] using rotated_quartic_second T hf (0, u) (0, v)

theorem rotated_quartic_mixed {k : ℕ} (T : ChartFrame 2) {f : Block k → ℂ}
    (hf : AnalyticAt ℂ f 0) (u : Fin 2 → ℂ) :
    hardGradientEval _ k (fderiv ℂ (fderiv ℂ (rotatedQuarticObjective T f)) 0 (u, 0)) =
      hardGradientEval _ k (fderiv ℂ (fderiv ℂ f) 0 (complexFrame T u, 0)) := by
  ext i
  simpa [hardGradientEval] using rotated_quartic_second T hf (u, 0) (0, Pi.single i 1)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
