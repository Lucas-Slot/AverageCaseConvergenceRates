import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StationaryParameterVariation
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A common holomorphic stationary section on a neighborhood of arbitrary
coefficient parameters satisfying the strict hard gradient and Hessian
tests. The parameters under test may form a closed real convex hull. -/

noncomputable section
open Set Metric Complex Filter
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private def hardHessianRestriction (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (k : ℕ) :
    ((E × (Fin k → ℂ)) →L[ℂ] (E × (Fin k → ℂ)) →L[ℂ] ℂ) →ₗ[ℂ] ComplexHessian k where
  toFun T := T.bilinearComp (ContinuousLinearMap.inr ℂ E _) (ContinuousLinearMap.inr ℂ E _)
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

theorem protected_parameter_section {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E] {k : ℕ} (s : Set E) {R : ℝ} (hR : 0 < R)
    (f : E × (Fin k → ℂ) → ℂ)
    (ha : ∀ x ∈ s, ∀ w ∈ closedBall 0 R, AnalyticAt ℂ f (x,w))
    (hstart : ∀ x ∈ s, ‖fiberGradient f (x,0)‖ < R/2)
    (hh : ∀ x ∈ s, ∀ w ∈ closedBall 0 R, ‖fiberHessian f (x,w)-diagonalHessian k 2‖ < 1) :
    ∃ (U : Set E) (G : E → (Fin k → ℂ)), IsOpen U ∧ s ⊆ U ∧
      ∀ x ∈ U, AnalyticAt ℂ G x ∧ ‖G x‖ ≤ ‖fiberGradient f (x,0)‖ ∧
        ‖G x‖ ≤ 3*R/4 ∧ fiberGradient f (x,G x) = 0 ∧
        (∀ w ∈ closedBall 0 R, fiberGradient f (x,w) = 0 → w = G x) ∧
        AnalyticAt ℂ f (x,G x) := by
  let V : Set (E × (Fin k → ℂ)) :=
    {u | AnalyticAt ℂ f u ∧ ‖fiberHessian f u-diagonalHessian k 2‖ < 1}
  have hV : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro u hu
    obtain ⟨hu₁,hu₂⟩ := hu
    have H : ContinuousAt (fiberHessian f) u :=
      (hardHessianRestriction E k).toContinuousLinearMap.continuous.continuousAt.comp hu₁.fderiv.fderiv.continuousAt
    exact Filter.inter_mem ((isOpen_analyticAt ℂ f).mem_nhds hu₁)
      (((H.sub continuousAt_const).norm).eventually_lt_const hu₂)
  let W : Set E := {x | AnalyticAt ℂ f (x,0) ∧ ‖fiberGradient f (x,0)‖ < R/2}
  let η (x : E) := (x,(0 : Fin k → ℂ))
  have hη : Continuous η := continuous_id.prodMk continuous_const
  have hW : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨hx₁,hx₂⟩ := hx
    have hgrad : ContinuousAt (fun y ↦ fiberGradient f (η y)) x :=
      (hardGradientEval E k).continuous.continuousAt.comp (hx₁.fderiv.continuousAt.comp (f := η) hη.continuousAt)
    exact Filter.inter_mem (hη.continuousAt ((isOpen_analyticAt ℂ f).mem_nhds hx₁))
      (hgrad.norm.eventually_lt_const hx₂)
  let T : Set E := {x | ∀ w ∈ closedBall (0 : Fin k → ℂ) R, (x,w) ∈ V}
  have hT : IsOpen T := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have hsub : ({x} : Set E) ×ˢ closedBall (0 : Fin k → ℂ) R ⊆ V := by
      rintro ⟨y,w⟩ ⟨rfl,hw⟩
      exact hx w hw
    obtain ⟨A,B,hA,_,hxA,hB,hab⟩ := generalized_tube_lemma isCompact_singleton
      (isCompact_closedBall (0 : Fin k → ℂ) R) hV hsub
    exact mem_of_superset (hA.mem_nhds (hxA (mem_singleton x))) (fun y hy w hw ↦ hab ⟨hy,hB hw⟩)
  let U := W ∩ T
  have hU : IsOpen U := hW.inter hT
  have hs : s ⊆ U := by
    intro x hx
    exact ⟨⟨ha x hx 0 (mem_closedBall_self hR.le),hstart x hx⟩,fun w hw ↦ ⟨ha _ hx _ hw,hh _ hx _ hw⟩⟩
  have hfa (x) (hx : x ∈ U) (w) (hw : w ∈ closedBall 0 R) : AnalyticAt ℂ f (x,w) := (hx.2 w hw).1
  obtain ⟨G,hG⟩ := fiber_gradient_graph hU hR f hfa (fun x hx ↦ hx.1.2.le) (fun x hx w hw ↦ (hx.2 w hw).2.le)
  refine ⟨U,G,hU,hs,?_⟩
  intro x hx
  obtain ⟨hb,hg,hz,hga,hu,_⟩ := hG x hx
  exact ⟨hga,hg,hb,hz,hu,hfa x hx _ (mem_closedBall_zero_iff.mpr (hb.trans (by linarith)))⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
