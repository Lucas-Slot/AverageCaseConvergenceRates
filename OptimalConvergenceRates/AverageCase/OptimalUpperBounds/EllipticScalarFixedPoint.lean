import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StationaryNewton
import Mathlib.Analysis.Complex.Liouville

/-! A holomorphic scalar fixed point with a prescribed parameter domain.
Smallness on the half-disk supplies the derivative bound on the quarter-disk. -/

noncomputable section

open Set Metric Complex
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem elliptic_scalar_fixed_point {U : Set E} (hU : IsOpen U) {T : E × ℂ → ℂ}
    {q : ℝ} (hq : q ≤ 1/16)
    (hT : ∀ x ∈ U, ∀ t : ℂ, ‖t‖ ≤ 1/2 → AnalyticAt ℂ T (x,t) ∧ ‖T (x,t)‖ ≤ q) :
    ∃ G : E → ℂ, ∀ x ∈ U, ‖G x‖ ≤ q ∧ T (x,G x) = G x ∧ AnalyticAt ℂ G x ∧
      ∀ t : ℂ, ‖t‖ ≤ 1/4 → T (x,t) = t → t = G x := by
  let F (z : E × ℂ) := z.2-T z
  have hhalf {t : ℂ} (ht : t ∈ closedBall 0 (1/4)) : ‖t‖ ≤ 1/2 :=
    (mem_closedBall_zero_iff.mp ht).trans (by norm_num)
  have han (x : E) (hx : x ∈ U) (t : ℂ) (ht : t ∈ closedBall 0 (1/4)) : AnalyticAt ℂ F (x,t) :=
    analyticAt_snd.sub (hT x hx t (hhalf ht)).1
  have hstart (x : E) (hx : x ∈ U) : ‖F (x,0)‖ ≤ (1 : ℝ)*(1/4)/4 := by
    simpa [F] using ((hT x hx 0 (by norm_num)).2.trans (hq.trans (by norm_num : (1/16 : ℝ) ≤ 1*(1/4)/4)))
  have hd (x : E) (hx : x ∈ U) (t : ℂ) (ht : t ∈ closedBall 0 (1/4)) :
      ‖deriv (fun w : ℂ ↦ F (x,w)) t - ((1 : ℝ) : ℂ)‖ ≤ 1/2 := by
    let V (w : ℂ) := T (x,w)
    have hinc (w : ℂ) (hw : w ∈ closedBall t (1/4)) : ‖w‖ ≤ 1/2 := by
      have hh := norm_sub_norm_le w t
      have hwt : ‖w-t‖ ≤ 1/4 := by simpa [mem_closedBall,dist_eq_norm] using hw
      linarith only [hh,hwt,mem_closedBall_zero_iff.mp ht]
    have hV : AnalyticOnNhd ℂ V (closedBall t (1/4)) := fun w hw ↦
      (hT x hx w (hinc w hw)).1.comp (analyticAt_const.prod analyticAt_id)
    have hdiff : DiffContOnCl ℂ V (ball t (1/4)) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball t (by norm_num : (1/4 : ℝ) ≠ 0)]
      exact hV.differentiableOn
    have H := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1/4) hdiff
      (fun w hw ↦ (hT x hx w (hinc w (sphere_subset_closedBall hw))).2)
    have hder : HasDerivAt (fun w : ℂ ↦ F (x,w)) (1-deriv V t) t :=
      (hasDerivAt_id t).sub (hV t (mem_closedBall_self (by norm_num))).differentiableAt.hasDerivAt
    rw [hder.deriv,Complex.ofReal_one,show (1-deriv V t)-1 = -deriv V t by ring,norm_neg]
    linarith only [H,hq]
  obtain ⟨G,hG⟩ := scalar_stationary_graph hU (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1/4) han hstart hd
  refine ⟨G,?_⟩
  intro x hx
  obtain ⟨hG₀,hzero,ha,hunique⟩ := hG x hx
  have he : T (x,G x) = G x := (sub_eq_zero.mp hzero).symm
  exact ⟨he ▸ (hT x hx _ (by linarith only [hG₀])).2,he,ha,
    fun t ht h ↦ hunique t (mem_closedBall_zero_iff.mpr ht) (sub_eq_zero.mpr h.symm)⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
