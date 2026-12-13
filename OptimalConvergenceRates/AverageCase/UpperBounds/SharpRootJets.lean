import OptimalConvergenceRates.AverageCase.UpperBounds.GoodEventSmoothFactors

/-!
# Sharp jets of a positive square root

The highest derivative is isolated after freezing one value factor in the identity
`w * w = F`.  The remaining product contains `w - w x`, so its zeroth-order term vanishes
and only strictly lower derivatives of `w` occur.
-/

open Finset Set Filter
open scoped BigOperators Topology

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem sharpRoot_highDerivative_isolation
    {m : ℕ} (hm : 1 ≤ m) {F w : E → ℝ} {x : E}
    (hF : ContDiff ℝ (m + 1) F) (hw : ContDiff ℝ (m + 1) w)
    (hsq : (fun y ↦ w y * w y) =ᶠ[𝓝 x] F) (hwx : 0 ≤ w x) :
    2 * w x * ‖iteratedFDeriv ℝ (m + 1) w x‖ ≤
      ‖iteratedFDeriv ℝ (m + 1) F x‖ +
        2 * ∑ i ∈ Finset.range m, (m.choose (i + 1) : ℝ) *
          ‖iteratedFDeriv ℝ (i + 1) w x‖ *
            ‖iteratedFDeriv ℝ (m - i) w x‖ := by
  let dw : E → (E →L[ℝ] ℝ) := fderiv ℝ w
  let frozen : E → (E →L[ℝ] ℝ) := fun y ↦ (2 * w x) • dw y
  let remainder : E → (E →L[ℝ] ℝ) :=
    fun y ↦ (2 * (w y - w x)) • dw y
  have hdw : ContDiff ℝ m dw := by
    exact hw.fderiv_right (m := m) (by norm_num)
  have hfrozen : ContDiff ℝ m frozen := by
    exact hdw.const_smul (2 * w x)
  have hscalar : ContDiff ℝ m (fun y ↦ 2 * (w y - w x)) := by
    exact contDiff_const.mul ((hw.of_le (by norm_num)).sub contDiff_const)
  have hremainder : ContDiff ℝ m remainder := by
    exact hscalar.smul hdw
  have hderivSquare :
      (fun y ↦ fderiv ℝ (fun z ↦ w z * w z) y) =
        fun y ↦ frozen y + remainder y := by
    funext y
    change fderiv ℝ (w * w) y = _
    rw [fderiv_mul (hw.differentiable (by norm_num)).differentiableAt
      (hw.differentiable (by norm_num)).differentiableAt]
    dsimp [frozen, remainder, dw]
    module
  have hhigh :
      iteratedFDeriv ℝ m (fderiv ℝ (fun z ↦ w z * w z)) x =
        iteratedFDeriv ℝ m (fderiv ℝ F) x := by
    have heq := (hsq.iteratedFDeriv ℝ (m + 1)).self_of_nhds
    rw [iteratedFDeriv_succ_eq_comp_right,
      iteratedFDeriv_succ_eq_comp_right] at heq
    exact (continuousMultilinearCurryRightEquiv' ℝ m E ℝ).symm.injective heq
  have hsplit :
      iteratedFDeriv ℝ m (fderiv ℝ F) x =
        iteratedFDeriv ℝ m frozen x + iteratedFDeriv ℝ m remainder x := by
    rw [← hhigh]
    change iteratedFDeriv ℝ m (fun y ↦ fderiv ℝ (fun z ↦ w z * w z) y) x = _
    rw [hderivSquare]
    exact fun_iteratedFDeriv_add_apply hfrozen.contDiffAt hremainder.contDiffAt
  have hfrozenNorm :
      ‖iteratedFDeriv ℝ m frozen x‖ =
        2 * w x * ‖iteratedFDeriv ℝ (m + 1) w x‖ := by
    rw [show frozen = (2 * w x) • dw by rfl,
      iteratedFDeriv_const_smul_apply hdw.contDiffAt, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num) hwx),
      norm_iteratedFDeriv_fderiv]
  have hreverse : ‖iteratedFDeriv ℝ m frozen x‖ ≤
      ‖iteratedFDeriv ℝ m (fderiv ℝ F) x‖ +
        ‖iteratedFDeriv ℝ m remainder x‖ := by
    rw [hsplit]
    exact norm_le_add_norm_add _ _
  have hremainderBound : ‖iteratedFDeriv ℝ m remainder x‖ ≤
      2 * ∑ i ∈ Finset.range m, (m.choose (i + 1) : ℝ) *
        ‖iteratedFDeriv ℝ (i + 1) w x‖ *
          ‖iteratedFDeriv ℝ (m - i) w x‖ := by
    have hproduct := norm_iteratedFDeriv_smul_le hscalar hdw x
      (n := m) (by exact_mod_cast le_rfl)
    change ‖iteratedFDeriv ℝ m remainder x‖ ≤ _ at hproduct
    calc
      ‖iteratedFDeriv ℝ m remainder x‖ ≤
          ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (fun y ↦ 2 * (w y - w x)) x‖ *
              ‖iteratedFDeriv ℝ (m - i) dw x‖ := hproduct
      _ = 2 * ∑ i ∈ Finset.range m, (m.choose (i + 1) : ℝ) *
            ‖iteratedFDeriv ℝ (i + 1) w x‖ *
              ‖iteratedFDeriv ℝ (m - i) w x‖ := by
        have hscalarZero :
            ‖iteratedFDeriv ℝ 0 (fun y ↦ 2 * (w y - w x)) x‖ = 0 := by
          simp
        have hscalarDeriv (k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) :
            ‖iteratedFDeriv ℝ k (fun y ↦ 2 * (w y - w x)) x‖ =
              2 * ‖iteratedFDeriv ℝ k w x‖ := by
          have hwk : ContDiffAt ℝ k w x :=
            (hw.of_le (by exact_mod_cast hkm.trans (Nat.le_succ m))).contDiffAt
          have hsub : ContDiffAt ℝ k (fun y ↦ w y - w x) x :=
            hwk.sub contDiffAt_const
          rw [show (fun y ↦ 2 * (w y - w x)) =
              (2 : ℝ) • (fun y ↦ w y - w x) by
                funext y; simp [smul_eq_mul],
            iteratedFDeriv_const_smul_apply hsub, norm_smul,
            fun_iteratedFDeriv_sub_apply hwk contDiffAt_const,
            iteratedFDeriv_const_of_ne (by omega)]
          simp [Real.norm_eq_abs]
        have hdwDeriv (i : ℕ) (hi : i < m) :
            ‖iteratedFDeriv ℝ (m - (i + 1)) dw x‖ =
              ‖iteratedFDeriv ℝ (m - i) w x‖ := by
          rw [norm_iteratedFDeriv_fderiv]
          have hidx : m - (i + 1) + 1 = m - i := by omega
          rw [hidx]
        rw [Finset.sum_range_succ', hscalarZero]
        simp only [mul_zero, zero_mul, add_zero, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        have him : i < m := Finset.mem_range.mp hi
        rw [hscalarDeriv (i + 1) (by omega) (by omega), hdwDeriv i him]
        ring
  rw [hfrozenNorm, norm_iteratedFDeriv_fderiv] at hreverse
  exact hreverse.trans (add_le_add_right hremainderBound _)

end OptimalConvergenceRates.AverageCase.UpperBounds
