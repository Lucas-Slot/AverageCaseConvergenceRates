import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StationaryNewton
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StationarySquare
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.DiskReflection
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! A bounded stationary square on the original product chart, with a nonnegative
real residual on the projected parameter set. -/

noncomputable section

open Set Metric Complex Filter
open scoped Topology ComplexOrder ComplexConjugate
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem chart_fiber_deriv {f : E × ℂ → ℂ} {x : E} {z : ℂ} (hf : DifferentiableAt ℂ f (x,z)) :
    deriv (fun t ↦ f (x,t)) z = fderiv ℂ f (x,z) (0,1) :=
  (hf.hasFDerivAt.comp_hasDerivAt z (HasDerivAt.prodMk (hasDerivAt_const z x) (hasDerivAt_id z))).deriv

private theorem analytic_fiber_deriv {U : Set E} (hU : IsOpen U) {f : E × ℂ → ℂ} {R : ℝ}
    (hf : ∀ x ∈ U, ∀ z ∈ ball 0 R, AnalyticAt ℂ f (x,z)) {x : E} (hx : x ∈ U)
    {z : ℂ} (hz : z ∈ ball 0 R) :
    AnalyticAt ℂ (fun p : E × ℂ ↦ deriv (fun t ↦ f (p.1,t)) p.2) (x,z) := by
  let L := ContinuousLinearMap.apply ℂ ℂ ((0,1) : E × ℂ)
  have H := (L.analyticAt _).comp (hf x hx z hz).fderiv
  apply H.congr
  filter_upwards [(hU.prod isOpen_ball).mem_nhds (show (x,z) ∈ U ×ˢ ball 0 R from ⟨hx,hz⟩)] with p hp
  exact (chart_fiber_deriv (hf _ hp.1 _ hp.2).differentiableAt).symm

/-- A nonnegative analytic fiber with curvature near a positive number splits on the
original quarter disk. Both the stationary value and the square factor are analytic
in the parameters. The residual is nonnegative on the same real parameter set. -/
theorem analytic_split {U S : Set E} (hU : IsOpen U) {f : E × ℂ → ℂ} {R a M : ℝ}
    (hR : 0 < R) (ha : 0 < a)
    (hf : ∀ x ∈ U, ∀ z ∈ ball 0 R, AnalyticAt ℂ f (x,z))
    (hM : ∀ x ∈ U, ∀ z ∈ ball 0 R, ‖f (x,z)‖ ≤ M)
    (hn : ∀ x ∈ U ∩ S, NonnegativeDiameter (fun z ↦ f (x,z)) R)
    (hstart : ∀ x ∈ U, ‖deriv (fun z ↦ f (x,z)) 0‖ ≤ a*R/16)
    (hder : ∀ x ∈ U, ∀ z ∈ ball 0 R,
      ‖deriv (deriv (fun t : ℂ ↦ f (x,t))) z - (a:ℂ)‖ ≤ a/4) :
    ∃ (g b : E → ℂ) (h : E × ℂ → ℂ), ∀ x ∈ U,
      ‖g x‖ ≤ 3*R/16 ∧ deriv (fun z ↦ f (x,z)) (g x) = 0 ∧ AnalyticAt ℂ g x ∧
      (x ∈ S → (g x).im = 0) ∧ ‖deriv (deriv (fun z ↦ f (x,z))) (g x) - (a:ℂ)‖ ≤ a/4 ∧
      b x = f (x,g x) ∧ AnalyticAt ℂ b x ∧ ‖b x‖ ≤ M ∧ (x ∈ S → 0 ≤ b x) ∧
      ∀ z ∈ ball 0 (R/4), AnalyticAt ℂ h (x,z) ∧ f (x,z) = b x + h (x,z)^2 ∧
        ‖h (x,z)‖^2 ≤ 2*M ∧ (x ∈ S → z.im = 0 → (h (x,z)).im = 0) := by
  let F (p : E × ℂ) := deriv (fun z ↦ f (p.1,z)) p.2
  have hi {z : ℂ} (hz : z ∈ closedBall 0 (R/4)) : z ∈ ball 0 R :=
    mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt (by linarith))
  obtain ⟨g,hg⟩ := scalar_stationary_graph (F := F) hU ha (by positivity : 0 < R/4)
    (fun x hx z hz ↦ analytic_fiber_deriv hU hf hx (hi hz))
    (fun x hx ↦ by dsimp [F]; linarith [hstart x hx])
    (fun x hx z hz ↦ by dsimp [F]; linarith [hder x hx z (hi hz)])
  have hnorm (x) (hx : x ∈ U) : ‖g x‖ ≤ 3*R/16 := by linarith [(hg x hx).1]
  have hgr (x) (hx : x ∈ U) : g x ∈ ball 0 R :=
    mem_ball_zero_iff.mpr (by linarith [hnorm x hx])
  have realGraph (x) (hx : x ∈ U) (hs : x ∈ S) : (g x).im = 0 := by
    let u (t : ℂ) := f (x,t)
    have hu : AnalyticOnNhd ℂ u (ball 0 R) := fun z hz ↦
      (hf x hx z hz).comp (f := fun t : ℂ ↦ (x,t)) (analyticAt_const.prod analyticAt_id)
    have he := diskReflect_eq hR hu (hn x ⟨hx,hs⟩)
    apply stationary_real_of_unique (F := fun z ↦ F (x,z)) (R := R/4)
      (mem_closedBall_zero_iff.mpr (by linarith [hnorm x hx])) (hg x hx).2.1 (hg x hx).2.2.2
    intro w hw
    have hc : conj w ∈ ball 0 R := by simpa [mem_ball_zero_iff] using hi hw
    have hd := (hu w (hi hw)).differentiableAt.hasDerivAt.conj_conj
    have hh : diskReflect u =ᶠ[𝓝 (conj w)] u := he.eventuallyEq_of_mem (isOpen_ball.mem_nhds hc)
    exact (hd.congr_of_eventuallyEq hh.symm).deriv
  let f' (p : E × ℂ) := f (p.1,g p.1 + p.2)
  have hm (x) (hx : x ∈ U) (z : ℂ) (hz : z ∈ ball 0 (R/2)) : g x + z ∈ ball 0 R :=
    mem_ball_zero_iff.mpr (by linarith [norm_add_le (g x) z,hnorm x hx,mem_ball_zero_iff.mp hz])
  obtain ⟨v,hv⟩ := analytic_stationary_square (U := U) (f := f') (R := R/2) (a := a) (δ := a/4)
    (by positivity) (by positivity) (by linarith)
    (fun x hx z hz ↦ (hf x hx _ (hm x hx z hz)).comp (f := fun p : E × ℂ ↦ (p.1,g p.1 + p.2))
      (analyticAt_fst.prod (((hg x hx).2.2.1.comp analyticAt_fst).add analyticAt_snd)))
    (fun x hx ↦ by
      change deriv (fun z ↦ (fun t ↦ f (x,t)) (g x + z)) 0 = 0
      rw [deriv_comp_const_add (fun t ↦ f (x,t)) (g x) 0, add_zero]
      exact (hg x hx).2.1)
    (fun x hx z hz ↦ by
      have hh : deriv (fun t ↦ f' (x,t)) = fun t ↦ deriv (fun u ↦ f (x,u)) (g x + t) :=
        funext (fun t ↦ deriv_comp_const_add (fun u ↦ f (x,u)) (g x) t)
      rw [hh, deriv_comp_const_add]
      exact hder x hx _ (hm x hx z hz))
  refine ⟨g, fun x ↦ f (x,g x), fun p ↦ v (p.1,p.2-g p.1), ?_⟩
  intro x hx
  have hb (hs : x ∈ S) : 0 ≤ f (x,g x) := by
    have eq' : ((g x).re : ℂ) = g x := by apply Complex.ext <;> simp [realGraph x hx hs]
    simpa only [eq'] using hn x ⟨hx,hs⟩ (g x).re (eq' ▸ hgr x hx)
  refine ⟨hnorm x hx,(hg x hx).2.1,(hg x hx).2.2.1,realGraph x hx,hder x hx _ (hgr x hx),rfl,
    (hf x hx _ (hgr x hx)).comp (f := fun y : E ↦ (y,g y)) (analyticAt_id.prod (hg x hx).2.2.1),hM x hx _ (hgr x hx),hb,?_⟩
  intro z hz
  have hz' : z-g x ∈ ball 0 (R/2) := mem_ball_zero_iff.mpr
    (by linarith [norm_sub_le z (g x),mem_ball_zero_iff.mp hz,hnorm x hx])
  obtain ⟨hva,he,_,hr⟩ := hv x hx _ hz'
  have eq : f (x,z) = f (x,g x) + v (x,z-g x)^2 := by simpa [f'] using he
  have hzR : z ∈ ball 0 R := hi (ball_subset_closedBall hz)
  refine ⟨hva.comp (f := fun p : E × ℂ ↦ (p.1,p.2-g p.1)) (analyticAt_fst.prod (analyticAt_snd.sub ((hg x hx).2.2.1.comp analyticAt_fst))),eq,?_,?_⟩
  · rw [← norm_pow, show v (x,z-g x)^2 = f (x,z) - f (x,g x) by linear_combination -eq]
    linarith [norm_sub_le (f (x,z)) (f (x,g x)), hM x hx z hzR,hM x hx _ (hgr x hx)]
  · intro hs hzr
    have eq' : (z.re : ℂ) = z := by apply Complex.ext <;> simp [hzr]
    have hp : 0 ≤ f (x,z) := by simpa only [eq'] using hn x ⟨hx,hs⟩ z.re (eq' ▸ hzR)
    apply hr (by simp [hzr,realGraph x hx hs])
    simp [f', ← (Complex.nonneg_iff.mp hp).2, ← (Complex.nonneg_iff.mp (hb hs)).2]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
