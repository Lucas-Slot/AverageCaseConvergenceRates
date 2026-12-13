import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellChordStationary
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellChordCauchy

/-! # The angular error from shifting a signed chord to its true minimum -/

noncomputable section
open Set Metric Complex
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- The shift from the unperturbed radial chord to the true stationary chord
costs at most `3t²/4` on the entire complex parameter domain. This is the
holomorphic value estimate used before Cauchy's fourth derivative bound. -/
theorem elliptic_chord_stationary_value {U : Set ℂ} (hU : IsOpen U) {t R : ℝ}
    (ht : 0 ≤ t) (hR : t/2 < R) (E B C : ℂ × ℂ → ℂ)
    (hE : ∀ a ∈ U, ∀ q ∈ ball (0:ℂ) R, AnalyticAt ℂ E (a,q))
    (hB : ∀ a ∈ U, ∀ q ∈ ball (0:ℂ) R, AnalyticAt ℂ B (a,q))
    (h₁ : ∀ a ∈ U, ∀ q ∈ closedBall (0:ℂ) R, HasDerivAt (fun z ↦ E (a,z)) (B (a,q)) q)
    (h₂ : ∀ a ∈ U, ∀ q ∈ closedBall (0:ℂ) R, HasDerivAt (fun z ↦ B (a,z)) (C (a,q)) q)
    (hb : ∀ a ∈ U, ∀ q ∈ closedBall (0:ℂ) R, ‖B (a,q)‖ ≤ t)
    (hc : ∀ a ∈ U, ∀ q ∈ closedBall (0:ℂ) R, ‖C (a,q)‖ ≤ 1) :
    ∃ G V : ℂ → ℂ, ∀ a ∈ U, ‖G a‖ ≤ t/2 ∧ 2*G a+B (a,G a)=0 ∧ AnalyticAt ℂ G a ∧
      V a=G a^2+E (a,G a)-E (a,0) ∧ ‖V a‖ ≤ 3*t^2/4 ∧ AnalyticAt ℂ V a ∧
      ∀ q ∈ closedBall (0:ℂ) R, 2*q+B (a,q)=0 → q=G a := by
  obtain ⟨G,H⟩ := elliptic_chord_stationary_graph hU ht hR B C hB h₂ hb hc
  let V (a : ℂ) := G a^2+(E (a,G a)-E (a,0))
  refine ⟨G,V,?_⟩
  intro a ha
  obtain ⟨hg,hcrit,hgan,huniq⟩ := H a ha
  have hgr : G a ∈ ball (0:ℂ) R := mem_ball_zero_iff.mpr (hg.trans_lt hR)
  have hz : (0:ℂ) ∈ ball (0:ℂ) R := mem_ball_self ((by positivity : 0 ≤ t/2).trans_lt hR)
  have Hdiff := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun q hq ↦ (h₁ a ha q hq).hasDerivWithinAt) (hb a ha) (convex_closedBall (0:ℂ) R)
    (ball_subset_closedBall hz) (ball_subset_closedBall hgr)
  rw [sub_zero] at Hdiff
  refine ⟨hg,hcrit,hgan,by dsimp only [V]; ring,?_,?_,huniq⟩
  · calc ‖V a‖ ≤ ‖G a^2‖+‖E (a,G a)-E (a,0)‖ := norm_add_le .. 
         _ ≤ (t/2)^2+t*(t/2) := by
           rw [norm_pow]
           exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hg _) (Hdiff.trans (mul_le_mul_of_nonneg_left hg ht))
         _ = _ := by ring
  · exact (hgan.pow 2).add (((hE a ha _ hgr).comp (f := fun z ↦ (z,G z)) (analyticAt_id.prod hgan)).sub
      ((hE a ha _ hz).comp (f := fun z : ℂ ↦ (z,0)) (analyticAt_id.prod analyticAt_const)))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
