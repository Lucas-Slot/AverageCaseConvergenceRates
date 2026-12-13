import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StationaryGraph
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The scalar stationary graph selected by the normalized Hessian test. -/

noncomputable section

open Set Metric Complex
open scoped ComplexConjugate
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- A fixed positive reference Hessian supplies a single Newton step on every parameter
fiber. The stationary graph lands inside three quarters of the disk, with room for
the square split on an inner quarter disk. -/
theorem scalar_stationary_graph {U : Set E} (hU : IsOpen U) {F : E × ℂ → ℂ} {a R : ℝ}
    (ha : 0 < a) (hR : 0 < R)
    (hf : ∀ x ∈ U, ∀ z ∈ closedBall 0 R, AnalyticAt ℂ F (x,z))
    (hstart : ∀ x ∈ U, ‖F (x,0)‖ ≤ a*R/4)
    (hder : ∀ x ∈ U, ∀ z ∈ closedBall 0 R, ‖deriv (fun t : ℂ ↦ F (x,t)) z - (a:ℂ)‖ ≤ a/2) :
    ∃ G : E → ℂ, ∀ x ∈ U, ‖G x‖ ≤ 3*R/4 ∧ F (x,G x) = 0 ∧ AnalyticAt ℂ G x ∧
      ∀ z ∈ closedBall 0 R, F (x,z) = 0 → z = G x := by
  let T (x : E) (z : ℂ) := z - F (x,z)/a
  let D (x : E) (z : ℂ) := deriv (fun t : ℂ ↦ F (x,t)) z
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hfib (x) (hx : x ∈ U) (z) (hz : z ∈ closedBall 0 R) :
      HasDerivAt (fun t ↦ F (x,t)) (D x z) z :=
    ((hf x hx z hz).comp (f := fun t : ℂ ↦ (x,t)) (analyticAt_const.prod analyticAt_id)).differentiableAt.hasDerivAt
  have hstep (x) (hx : x ∈ U) (z) (hz : z ∈ closedBall 0 R) :
      HasDerivAt (T x) (1-D x z/a) z :=
    (hasDerivAt_id z).sub ((hfib x hx z hz).div_const _)
  have hLip (x) (hx : x ∈ U) : LipschitzOnWith (1/2 : NNReal) (T x) (closedBall 0 R) := by
    apply (convex_closedBall (0 : ℂ) R).lipschitzOnWith_of_nnnorm_deriv_le
      (fun z hz ↦ (hstep x hx z hz).differentiableAt)
    intro z hz
    change ‖deriv (T x) z‖ ≤ (1/2 : ℝ)
    rw [(hstep x hx z hz).deriv, show 1 - D x z / a = ((a:ℂ) - D x z) / a by field_simp,
      norm_div, norm_sub_rev, norm_real, Real.norm_of_nonneg ha.le, div_le_iff₀ ha]
    linarith [hder x hx z hz]
  apply analytic_stationary_graph hU (by positivity : 0 ≤ 3*R/4) (by linarith) T F
    (by norm_num : (1/2 : NNReal) < 1) hLip
  · intro x hx z hz
    have H := (hLip x hx).dist_le_mul z hz 0 (mem_closedBall_self hR.le)
    simp only [dist_eq_norm, sub_zero, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at H
    have h₀ : ‖T x 0‖ ≤ R/4 := by
      simp only [T,zero_sub,norm_neg,norm_div,norm_real,Real.norm_of_nonneg ha.le]
      exact (div_le_iff₀ ha).mpr (by linarith [hstart x hx])
    have hh := norm_add_le (T x z-T x 0) (T x 0)
    rw [sub_add_cancel] at hh
    linarith [mem_closedBall_zero_iff.mp hz]
  · intro x hx z hz
    simp [T, ha']
  · intro x hx z hz
    exact hf x hx z (ball_subset_closedBall hz)
  · intro x hx z hz _
    have hz' := ball_subset_closedBall hz
    let L := fderiv ℂ F (x,z) ∘L ContinuousLinearMap.inr ℂ E ℂ
    have hL : L 1 = D x z := by
      have hh := ((hf x hx z hz').differentiableAt.hasFDerivAt.comp_hasDerivAt z
        ((hasDerivAt_const z x).prodMk (hasDerivAt_id z))).unique (hfib x hx z hz')
      exact hh
    have hd : D x z ≠ 0 := by
      intro h
      have H := hder x hx z hz'
      change ‖D x z - (a:ℂ)‖ ≤ _ at H
      rw [h,zero_sub,norm_neg,norm_real,Real.norm_of_nonneg ha.le] at H
      linarith
    have hval (w : ℂ) : L w = w * D x z := by
      rw [← hL, ← smul_eq_mul, ← map_smul]
      simp
    have hi : Function.Injective L := by
      intro u v huv
      rw [hval,hval] at huv
      exact mul_right_cancel₀ hd huv
    exact ⟨(LinearEquiv.ofInjectiveEndo L.toLinearMap hi).toContinuousLinearEquiv, rfl⟩

/-- For real parameters, a conjugation-symmetric scalar equation selects a real graph
point by uniqueness on the fiber. -/
theorem stationary_real_of_unique {F : ℂ → ℂ} {z : ℂ} {R : ℝ} (hz : z ∈ closedBall 0 R)
    (hs : F z = 0) (hu : ∀ w ∈ closedBall 0 R, F w = 0 → w = z)
    (hc : ∀ w ∈ closedBall 0 R, F (conj w) = conj (F w)) : z.im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  apply hu
  · simpa [mem_closedBall_zero_iff] using hz
  · rw [hc _ hz, hs, map_zero]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
