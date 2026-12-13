import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic

/-! A holomorphic stationary graph on a prescribed parameter domain. -/

noncomputable section

open Set Metric Filter Function
open scoped Topology ContDiff
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

/-- A uniformly contracting Newton step selects one stationary point throughout
the whole parameter set. The analytic implicit function theorem at those points
gives analyticity there, with the original prescribed parameter domain. -/
theorem analytic_stationary_graph {U : Set E} (hU : IsOpen U) {r R : ℝ} (hr : 0 ≤ r)
    (hrR : r < R) (T : E → Y → Y) (F : E × Y → Y) {k : NNReal} (hk : k < 1)
    (hT : ∀ a ∈ U, LipschitzOnWith k (T a) (closedBall 0 R))
    (hbound : ∀ a ∈ U, ∀ z ∈ closedBall 0 R, ‖T a z‖ ≤ r)
    (hfix : ∀ a ∈ U, ∀ z ∈ closedBall 0 R, T a z = z ↔ F (a,z) = 0)
    (ha : ∀ a ∈ U, ∀ z ∈ ball 0 R, AnalyticAt ℂ F (a,z))
    (hi : ∀ a ∈ U, ∀ z ∈ ball 0 R, F (a,z) = 0 →
      (fderiv ℂ F (a,z) ∘L ContinuousLinearMap.inr ℂ E Y).IsInvertible) :
    ∃ G : E → Y, ∀ a ∈ U, ‖G a‖ ≤ r ∧ F (a,G a) = 0 ∧ AnalyticAt ℂ G a ∧
      ∀ z ∈ closedBall 0 R, F (a,z) = 0 → z = G a := by
  classical
  have hpoint (a : E) (ah : a ∈ U) :
      ∃ z, ‖z‖ ≤ r ∧ F (a,z) = 0 ∧ ∀ y ∈ closedBall 0 R, F (a,y) = 0 → y = z := by
    let B : Set Y := closedBall 0 R
    have hm : MapsTo (T a) B B := fun z hz ↦ mem_closedBall_zero_iff.mpr ((hbound a ah z hz).trans hrR.le)
    have hcontract : ContractingWith k (hm.restrict (T a) B B) :=
      ⟨hk,fun x y ↦ hT a ah x.property y.property⟩
    have H := hcontract.exists_fixedPoint' (f := T a) isClosed_closedBall.isComplete hm
      (mem_closedBall_self (hr.trans hrR.le)) (edist_ne_top _ _)
    obtain ⟨z,hz,hzfix,_⟩ := H
    have hz' : T a z = z := hzfix
    refine ⟨z,hz' ▸ hbound a ah z hz,(hfix a ah z hz).mp hz',?_⟩
    intro y hy hyF
    have hf' : T a y = y := (hfix a ah y hy).mpr hyF
    have hh := (hT a ah).dist_le_mul y hy z hz
    rw [hz',hf'] at hh
    apply dist_eq_zero.mp
    by_contra hn
    have hp := mul_pos (sub_pos.mpr (show (k:ℝ) < 1 from hk)) ((show 0 ≤ dist y z from dist_nonneg).lt_of_ne (Ne.symm hn))
    linarith
  choose g hgr hgf hguniq using hpoint
  let G (a : E) := if h : a ∈ U then g a h else 0
  have H (a : E) (ah : a ∈ U) : G a = g a ah := dif_pos ah
  refine ⟨G,?_⟩
  intro a ah
  let z := G a
  have hz : z ∈ ball 0 R := mem_ball_zero_iff.mpr (by rw [show z = g a ah from H a ah]; exact (hgr a ah).trans_lt hrR)
  have he : F (a,z) = 0 := by change F (a,G a) = 0; rw [H a ah]; exact hgf a ah
  have hd : ContDiffAt ℂ ω F (a,z) := (ha a ah z hz).contDiffAt
  have hi' := hi a ah z hz he
  let J := hd.implicitFunction (by simp) hi'
  have hJ : J a = z := hd.implicitFunction_apply_self _ hi'
  have hdJ : ContDiffAt ℂ ω J a := hd.contDiffAt_implicitFunction _ hi'
  have hmem : ∀ᶠ u in 𝓝 a, J u ∈ ball 0 R := hdJ.continuousAt (isOpen_ball.mem_nhds (hJ.symm ▸ hz))
  have agree : G =ᶠ[𝓝 a] J := by
    filter_upwards [hU.mem_nhds ah,hmem,hd.eventually_apply_implicitFunction (by simp) hi'] with u hu huv hF
    exact ((hguniq u hu _ (ball_subset_closedBall huv) (hF.trans he)).trans (H u hu).symm).symm
  exact ⟨H a ah ▸ hgr a ah,he,hdJ.analyticAt.congr agree.symm,
    fun y hy hyF ↦ (hguniq a ah y hy hyF).trans (H a ah).symm⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
