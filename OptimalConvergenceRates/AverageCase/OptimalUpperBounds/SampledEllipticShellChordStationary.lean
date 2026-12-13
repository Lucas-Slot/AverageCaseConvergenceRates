import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StationaryGraph
import Mathlib.Analysis.Calculus.MeanValue

/-! # The holomorphic minimizer of a perturbed signed radial chord -/

noncomputable section
open Set Metric Complex
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- After translating the radial chord minimum to zero, its critical equation
is `2q+B=0`. Uniform bounds on `B` and its normal derivative select a single
holomorphic critical point throughout the parameter domain. -/
theorem elliptic_chord_stationary_graph {U : Set ℂ} (hU : IsOpen U) {t R : ℝ}
    (ht : 0 ≤ t) (hR : t/2 < R) (B C : ℂ × ℂ → ℂ)
    (hB : ∀ a ∈ U, ∀ q ∈ ball (0:ℂ) R, AnalyticAt ℂ B (a,q))
    (hC : ∀ a ∈ U, ∀ q ∈ closedBall (0:ℂ) R, HasDerivAt (fun z ↦ B (a,z)) (C (a,q)) q)
    (hb : ∀ a ∈ U, ∀ q ∈ closedBall (0:ℂ) R, ‖B (a,q)‖ ≤ t)
    (hc : ∀ a ∈ U, ∀ q ∈ closedBall (0:ℂ) R, ‖C (a,q)‖ ≤ 1) :
    ∃ G : ℂ → ℂ, ∀ a ∈ U, ‖G a‖ ≤ t/2 ∧ 2*G a+B (a,G a)=0 ∧ AnalyticAt ℂ G a ∧
      ∀ q ∈ closedBall (0:ℂ) R, 2*q+B (a,q)=0 → q=G a := by
  let T (a q : ℂ) := -B (a,q)/2
  let F (z : ℂ × ℂ) := 2*z.2+B z
  have ha (a) (ha : a ∈ U) (q) (hq : q ∈ ball (0:ℂ) R) : AnalyticAt ℂ F (a,q) :=
    (analyticAt_const.mul analyticAt_snd).add (hB a ha q hq)
  apply analytic_stationary_graph hU (by positivity : 0 ≤ t/2) hR T F (k:=(1/2:NNReal)) (by norm_num)
  · intro a hu
    apply (convex_closedBall (0:ℂ) R).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (f':=fun q ↦ -C (a,q)/2)
    · intro q hq
      exact ((hC a hu q hq).neg.div_const 2).hasDerivWithinAt
    · intro q hq
      change ‖-C (a,q)/2‖ ≤ ((1/2:NNReal):ℝ)
      simp [norm_div]; linarith only [hc a hu q hq]
  · intro a hu q hq
    simpa [T,norm_div] using div_le_div_of_nonneg_right (hb a hu q hq) (by norm_num : (0:ℝ) ≤ 2)
  · intro a hu q hq
    change -B (a,q)/2=q ↔ 2*q+B (a,q)=0
    constructor
    · intro H; linear_combination -2*H
    · intro H; linear_combination -H/2
  · exact ha
  · intro a hu q hq _
    have hz : (2:ℂ)+C (a,q) ≠ 0 := by
      intro h
      have hh : C (a,q) = -2 := by linear_combination h
      have H := hc a hu q (ball_subset_closedBall hq)
      rw [hh] at H
      norm_num at H
    have H₁ := (ha a hu q hq).differentiableAt.hasFDerivAt.comp q
      (hasFDerivAt_prodMk_right a q (𝕜:=ℂ))
    have H₂ := ((hasDerivAt_id q).const_mul (2:ℂ)).add (hC a hu q (ball_subset_closedBall hq))
    change HasDerivAt (fun z ↦ F (a,z)) (2*1+C (a,q)) q at H₂
    rw [mul_one] at H₂
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hz),?_⟩
    exact (H₁.unique H₂.hasFDerivAt).symm

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
