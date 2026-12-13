import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.QuarticSampledFlagRotation
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledPhysicalChartGerm
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalTiltMultiplier
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StationaryBlockPullback

/-! Block changes of coordinates for the five fixed planar rotations. -/

noncomputable section

open Set Metric Complex Finset
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem softFlagRotation_sum {h : ℕ} (T : ChartFrame 2) (v : Fin 2 → ℝ) (w : HardFlagAxis h → ℝ) :
    softFlagRotation h T (reindexFlag h (Sum.elim v w)) = reindexFlag h (Sum.elim (T v) w) := by
  rw [softFlagRotation, coordinateFlagFrame_reindex]
  rfl

theorem softFlagRotation_packReal {h : ℕ} (T : ChartFrame 2) (v : Fin 2 → ℝ) (w : Fin (1+h) → ℝ) :
    softFlagRotation h T (packFlagReal v w) = packFlagReal (T v) w := softFlagRotation_sum T v _

theorem rotated_physicalBlockPoint {h : ℕ} (T : ChartFrame 2) {a δ : ℝ} (ha : a ≠ 0) (hδ : δ ≠ 0)
    (N : (HardFlagAxis h → ℝ) ≃ₗ[ℝ] (HardFlagAxis h → ℝ)) (v : Fin 2 → ℝ) (w : Fin (1+h) → ℝ) :
    softFlagRotation h T (physicalBlockPoint ha (div_ne_zero hδ (two_ne_zero : (2:ℝ) ≠ 0)) N v w) =
      physicalBlockPoint ha hδ N ((1/2 : ℝ) • T v) ((1/2 : ℝ) • w) := by
  rw [physicalBlockPoint_formula, softFlagRotation_sum, physicalBlockPoint_formula, map_smul]
  apply congrArg (reindexFlag h)
  ext1 i
  cases i with
  | inl i => change (δ/2*a)*(T v i) = (δ*a)*(1/2*(T v i)); ring
  | inr i =>
    have H : ((1/2 : ℝ) • w) ∘ hardFlagIndex h = (1/2 : ℝ) • (w ∘ hardFlagIndex h) := rfl
    change (δ / 2) * N (w ∘ hardFlagIndex h) i = δ * N (((1 / 2 : ℝ) • w) ∘ hardFlagIndex h) i
    rw [H, map_smul, Pi.smul_apply, smul_eq_mul]
    ring

private theorem complex_vector_parts {n : ℕ} (z : Fin n → ℂ) :
    realSlice (fun i ↦ (z i).re) + Complex.I • realSlice (fun i ↦ (z i).im) = z := by
  funext i
  change ((z i).re : ℂ) + Complex.I * ((z i).im : ℂ) = z i
  simpa only [mul_comm Complex.I] using Complex.re_add_im (z i)

theorem complex_linear_on_flag_real {h n : ℕ}
    (A B : ((Fin 2 → ℂ) × (Fin (1+h) → ℂ)) →L[ℂ] (Fin n → ℂ))
    (H : ∀ (v : Fin 2 → ℝ) (w : Fin (1+h) → ℝ), A (realSlice v,realSlice w) = B (realSlice v,realSlice w)) :
    A = B := by
  apply ContinuousLinearMap.ext
  intro z
  let x := (realSlice (fun j ↦ (z.1 j).re), realSlice (fun j ↦ (z.2 j).re))
  let y := (realSlice (fun j ↦ (z.1 j).im), realSlice (fun j ↦ (z.2 j).im))
  have hz : x + Complex.I • y = z := Prod.ext (complex_vector_parts z.1) (complex_vector_parts z.2)
  rw [← hz, map_add, map_add, map_smul, map_smul, show A x = B x from H _ _, show A y = B y from H _ _]

theorem complex_softFlagRotation_pack {h : ℕ} (T : ChartFrame 2)
    (v : Fin 2 → ℂ) (w : Fin (1+h) → ℂ) :
    complexFrame (softFlagRotation h T) (packFlagProduct h (v,w)) =
      packFlagProduct h (complexFrame T v, w) := by
  let A := (complexFrame (softFlagRotation h T)).comp (packFlagProduct h).toContinuousLinearMap
  let B := (packFlagProduct h).toContinuousLinearMap.comp (softFrameMap (1+h) T)
  have he : A = B := complex_linear_on_flag_real A B (fun v w ↦ by
    change complexFrame _ (packFlagProduct h (realSlice v, realSlice w)) = packFlagProduct h (complexFrame T (realSlice v),realSlice w)
    rw [packFlagProduct_real, complexFrame_real, complexFrame_real, packFlagProduct_real, softFlagRotation_sum])
  exact DFunLike.congr_fun he (v,w)

theorem quarticTestRotation_complex_bound (i : Fin 5) (z : Fin 2 → ℂ) :
    ‖complexFrame (quarticTestRotation i) z‖ ≤ 2*‖z‖ ∧
      ‖complexFrame (quarticTestRotation i).symm z‖ ≤ 2*‖z‖ := by
  have H (U : ChartFrame 2) (h : ∀ k j, |U (Pi.single j 1) k| ≤ 1) :
      ‖complexFrame U z‖ ≤ 2*‖z‖ := by
    simpa using complexFrame_bound U h (show (0:ℝ) ≤ 1 by norm_num) z
  constructor <;> apply H <;> intro k j <;> fin_cases i <;> fin_cases k <;> fin_cases j <;>
    norm_num [quarticTestRotation, quarticTestAxis, Pi.single_apply]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
