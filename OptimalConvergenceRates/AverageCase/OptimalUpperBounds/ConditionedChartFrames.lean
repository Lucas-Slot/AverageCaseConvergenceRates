import OptimalConvergenceRates.AverageCase.Kostlan.UniformRationalJets
import OptimalConvergenceRates.AverageCase.Kostlan.MovingRationalJets
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Compact domains for joint Lebesgue sampling of centers and chart matrices. -/

noncomputable section

open Set Metric MeasureTheory Matrix Finset
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def conditionedCharts (n : ℕ) (B : ℝ) : Set (AffineParameters n) :=
  {p | ‖p‖ ≤ B ∧ ∀ v, ‖v‖ ≤ B*‖Matrix.mulVec p.2 v‖}

theorem conditionedCharts_compact (n : ℕ) (B : ℝ) : IsCompact (conditionedCharts n B) := by
  apply (isCompact_closedBall (0 : AffineParameters n) B).of_isClosed_subset
  · unfold conditionedCharts
    rw [Set.setOf_and, Set.setOf_forall]
    apply (isClosed_le continuous_norm continuous_const).inter
    apply isClosed_iInter
    intro v
    apply isClosed_le continuous_const (continuous_const.mul ?_)
    apply Continuous.norm
    apply continuous_pi
    intro i
    change Continuous fun p : AffineParameters n ↦ ∑ j, p.2 i j * v j
    fun_prop
  · exact fun p hp ↦ mem_closedBall_zero_iff.mpr hp.1

theorem conditionedCharts_frame {n : ℕ} {B : ℝ} (hB : 0 ≤ B) {p : AffineParameters n}
    (hp : p ∈ conditionedCharts n B) :
    ∃ U : ChartFrame n, p = (frameParameters p.1 U).1 ∧ ‖frameParameters p.1 U‖ ≤ max B (B^2) := by
  let L := Matrix.toLin' (p.2 : Matrix _ _ ℝ)
  have he (v) : L v = Matrix.mulVec p.2 v := rfl
  have hi : Function.Injective L := by
    intro x y hxy
    have H := hp.2 (x-y)
    rw [← he,map_sub,hxy,sub_self,norm_zero,mul_zero] at H
    exact sub_eq_zero.mp (norm_le_zero_iff.mp H)
  let U := LinearEquiv.ofInjectiveEndo L hi
  have hU (v) : U v = Matrix.mulVec p.2 v := rfl
  have hs (v) : ‖U.symm v‖ ≤ B*‖v‖ := by simpa only [← hU, U.apply_symm_apply] using hp.2 (U.symm v)
  have hparam : p = (frameParameters p.1 U).1 := by
    ext i j <;> simp [frameParameters,hU,Matrix.mulVec, dotProduct, Pi.single_apply]
  have hB' : 0 ≤ max B (B^2) := hB.trans (le_max_left ..)
  refine ⟨U,hparam,?_⟩
  apply max_le_iff.mpr
  refine ⟨hparam ▸ hp.1.trans (le_max_left ..),?_⟩
  apply max_le_iff.mpr
  constructor
  · change ‖-(U.symm p.1)‖ ≤ _
    rw [norm_neg]
    exact (hs p.1).trans ((mul_le_mul_of_nonneg_left ((norm_fst_le p).trans hp.1) hB).trans
      (by rw [← sq]; exact le_max_right ..))
  · apply (pi_norm_le_iff_of_nonneg hB').mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg hB').mpr
    intro j
    have hj : ‖(Pi.single j (1 : ℝ) : Fin n → ℝ)‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro k
      by_cases hk : j = k <;> simp [Pi.single_apply,hk]
    exact ((norm_le_pi_norm _ i).trans (hs _)).trans
      ((mul_le_of_le_one_right hB hj).trans (le_max_left ..))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
