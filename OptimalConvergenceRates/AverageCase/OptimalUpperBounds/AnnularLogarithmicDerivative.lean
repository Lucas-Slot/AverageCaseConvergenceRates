import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.AnnularDomain
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.BlaschkeDivision
import Mathlib.Analysis.Calculus.LogDeriv

/-! The boundary integrals of the logarithmic derivative on an annulus.
Removing an interior zero increases their difference by precisely 2πi. -/

noncomputable section

open Set Metric Complex Real MeasureTheory Filter
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def annularLogIntegral (f : ℂ → ℂ) (R : ℝ) : ℂ := ∮ z in C(0,R), logDeriv f z

private theorem analyticAt_logDeriv {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hz : f z ≠ 0) : AnalyticAt ℂ (logDeriv f) z := hf.deriv.div hf hz

theorem annular_log_integral_eq_of_nonzero {s R : ℝ} (hs : 0 < s) (hsR : s ≤ R)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (closedAnnulus s R))
    (hne : ∀ z ∈ closedAnnulus s R, f z ≠ 0) : annularLogIntegral f R = annularLogIntegral f s := by
  have H (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) R \ ball 0 s) : AnalyticAt ℂ (logDeriv f) z := by
    have hc : z ∈ closedAnnulus s R := ⟨le_of_not_gt (fun h ↦ hz.2 (mem_ball_zero_iff.mpr h)),
      mem_closedBall_zero_iff.mp hz.1⟩
    exact analyticAt_logDeriv (hf z hc) (hne z hc)
  apply circleIntegral_eq_of_differentiable_on_annulus_off_countable hs hsR countable_empty
  · exact fun z hz ↦ (H z hz).continuousAt.continuousWithinAt
  · exact fun z hz ↦ (H z ⟨ball_subset_closedBall hz.1.1,fun h ↦ hz.1.2 (ball_subset_closedBall h)⟩).differentiableAt

private theorem logIntegral_remove_zero {f g : ℂ → ℂ} {a : ℂ} (he : ∀ z, (z-a)*g z = f z)
    {t : ℝ} (ht : 0 ≤ t) (hat : ‖a‖ ≠ t)
    (hg : AnalyticOnNhd ℂ g (sphere 0 t)) (hn : ∀ z ∈ sphere (0 : ℂ) t, f z ≠ 0) :
    annularLogIntegral f t = (∮ z in C(0,t), (z-a)⁻¹) + annularLogIntegral g t := by
  have hza (z : ℂ) (hz : z ∈ sphere 0 t) : z-a ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ hat (by simpa [h,mem_sphere] using hz))
  have hgn (z : ℂ) (hz : z ∈ sphere 0 t) : g z ≠ 0 := fun h ↦ hn z hz (by rw [←he z,h,mul_zero])
  have hi : CircleIntegrable (fun z : ℂ ↦ (z-a)⁻¹) 0 t :=
    ((continuousOn_id.sub continuousOn_const).inv₀ hza).circleIntegrable ht
  have hj : CircleIntegrable (logDeriv g) 0 t :=
    (show AnalyticOnNhd ℂ (logDeriv g) (sphere 0 t) from
      fun z hz ↦ analyticAt_logDeriv (hg z hz) (hgn z hz)).continuousOn.circleIntegrable ht
  unfold annularLogIntegral
  rw [←circleIntegral.integral_add hi hj]
  apply circleIntegral.integral_congr ht
  intro z hz
  have hfun : (fun w : ℂ ↦ w-a)*g = f := funext he
  rw [←hfun,logDeriv_mul (f := fun w : ℂ ↦ w-a) (g := g) z (hza z hz) (hgn z hz)
    (differentiableAt_id.sub_const a) (hg z hz).differentiableAt]
  have hd : HasDerivAt (fun w : ℂ ↦ w-a) 1 z := (hasDerivAt_id z).sub_const a
  simp only [logDeriv,Pi.div_apply,hd.deriv,one_div]

theorem annular_log_integral_remove {s R : ℝ} (hs : 0 < s)
    {f g : ℂ → ℂ} {a : ℂ} (ha : a ∈ openAnnulus s R) (he : ∀ z, (z-a)*g z = f z)
    (hg : AnalyticOnNhd ℂ g (closedAnnulus s R)) (hn : ∀ z : ℂ, ‖z‖ = s ∨ ‖z‖ = R → f z ≠ 0) :
    annularLogIntegral f R - annularLogIntegral f s =
      (2*π*I) + (annularLogIntegral g R - annularLogIntegral g s) := by
  have hsr := ha.1.trans ha.2
  have hin : (sphere (0 : ℂ) s) ⊆ closedAnnulus s R := by
    intro z hz
    have hu : ‖z‖ = s := by simpa [mem_sphere] using hz
    exact ⟨hu.ge,hu.le.trans hsr.le⟩
  have hout : (sphere (0 : ℂ) R) ⊆ closedAnnulus s R := by
    intro z hz
    have hu : ‖z‖ = R := by simpa [mem_sphere] using hz
    exact ⟨hsr.le.trans hu.ge,hu.le⟩
  have hza (z : ℂ) (hz : ‖z‖ ≤ s) : z-a ≠ 0 := sub_ne_zero.mpr (fun h ↦ ha.1.not_ge (h ▸ hz))
  have hi : (∮ z in C(0,s), (z-a)⁻¹) = 0 := by
    apply circleIntegral_eq_zero_of_differentiable_on_off_countable hs.le countable_empty
    · exact (continuousOn_id.sub continuousOn_const).inv₀ (fun z hz ↦ hza z (mem_closedBall_zero_iff.mp hz))
    · exact fun z hz ↦ (differentiableAt_id.sub_const a).inv (hza z (mem_ball_zero_iff.mp hz.1).le)
  rw [logIntegral_remove_zero he (hs.trans hsr).le ha.2.ne (hg.mono hout)
        (fun z hz ↦ hn z (Or.inr (by simpa [mem_sphere] using hz))),
      logIntegral_remove_zero he hs.le ha.1.ne' (hg.mono hin)
        (fun z hz ↦ hn z (Or.inl (by simpa [mem_sphere] using hz))),
      circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_zero_iff.mpr ha.2),hi]
  ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
