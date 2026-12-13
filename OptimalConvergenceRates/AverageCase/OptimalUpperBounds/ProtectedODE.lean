import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.MeanValue

/-! A bounded Banach-space vector field on a fixed ball produces a whole
unit-time trajectory inside that ball, with its pointwise drift estimate. -/

noncomputable section

open Set Metric ODE
open scoped NNReal
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem protected_unit_flow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E → E) (x₀ : E) {a L K : NNReal} (hL : L ≤ a)
    (hlip : ∀ t ∈ Icc (0:ℝ) 1, LipschitzOnWith K (f t) (closedBall x₀ a))
    (hcont : ∀ x ∈ closedBall x₀ a, ContinuousOn (fun t ↦ f t x) (Icc 0 1))
    (hbound : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ closedBall x₀ a, ‖f t x‖ ≤ L) :
    ∃ γ : ℝ → E, γ 0=x₀ ∧ ∀ t ∈ Icc (0:ℝ) 1, γ t ∈ closedBall x₀ a ∧
      HasDerivWithinAt γ (f t (γ t)) (Icc 0 1) t ∧ ‖γ t-x₀‖ ≤ L*t := by
  let t₀ : Icc (0:ℝ) 1 := ⟨0,by norm_num⟩
  have hf : IsPicardLindelof f t₀ x₀ a 0 L K :=
    ⟨hlip,hcont,hbound,by simpa [t₀] using hL⟩
  obtain ⟨α,hα⟩ := FunSpace.exists_isFixedPt_next hf (mem_closedBall_self (x := x₀) (le_refl 0))
  have hstart : α.compProj 0=x₀ := by
    change α.compProj t₀=x₀
    rw [FunSpace.compProj_val,← hα,FunSpace.next_apply₀]
  have hder (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivWithinAt α.compProj (f t (α.compProj t)) (Icc 0 1) t := by
    apply hasDerivWithinAt_picard_Icc t₀.2 hf.continuousOn_uncurry α.continuous_compProj.continuousOn
      (fun _ _ ↦ α.compProj_mem_closedBall hf.mul_max_le) x₀ ht |>.congr_of_mem _ ht
    intro t' ht'
    nth_rw 1 [← hα]
    rw [FunSpace.compProj_of_mem ht',FunSpace.next_apply]
  refine ⟨α.compProj,hstart,fun t ht ↦ ⟨α.compProj_mem_closedBall hf.mul_max_le,hder t ht,?_⟩⟩
  have hvel (s : ℝ) (hs : s ∈ Ico (0:ℝ) 1) : ‖f s (α.compProj s)‖ ≤ L :=
    hbound s ⟨hs.1,hs.2.le⟩ _ (α.compProj_mem_closedBall hf.mul_max_le)
  simpa only [hstart,sub_zero] using norm_image_sub_le_of_norm_deriv_le_segment' hder hvel t ht

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
