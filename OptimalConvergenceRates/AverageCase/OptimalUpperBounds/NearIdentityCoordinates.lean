import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ChartDerivativeBounds
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StationaryGraph
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A uniformly protected holomorphic inverse for a coordinate change with
quadratically small error. Real symmetry and fixed coordinates pass to the inverse. -/

noncomputable section

open Set Metric Complex
open scoped ComplexConjugate
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem near_identity_coordinates {n : ℕ} {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M) :
    ∃ r : ℝ, 0 < r ∧ 4*r ≤ R ∧ ∀ e : (Fin n → ℂ) → (Fin n → ℂ), AnalyticOnNhd ℂ e (ball 0 R) →
      (∀ z ∈ ball 0 R, ‖e z‖ ≤ M*‖z‖^2) →
      ∃ I : (Fin n → ℂ) → (Fin n → ℂ), ∀ y ∈ ball 0 (r/4),
        ‖I y‖ ≤ r/2 ∧ I y+e (I y)=y ∧ AnalyticAt ℂ I y ∧
        ∀ z ∈ closedBall 0 r, z+e z=y → z=I y := by
  let r := min (R/4) (1/(128*(M+1)))
  have hr : 0 < r := by dsimp [r]; positivity
  have hrR : 4*r ≤ R := by linarith [min_le_left (R/4) (1/(128*(M+1)))]
  have hMr : 128*(M+1)*r ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  refine ⟨r,hr,hrR,?_⟩
  intro e ha hb
  let E := Fin n → ℂ
  let U := ball (0:E) (r/4)
  let F (p : E × E) := p.2+e p.2-p.1
  let T (y z : E) := y-e z
  have hsub {z : E} (hz : z ∈ closedBall 0 r) : z ∈ ball 0 R :=
    mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt (by linarith))
  have hd (z : E) (hz : z ∈ closedBall 0 r) : ‖fderiv ℂ e z‖ ≤ 1/2 := by
    have H := chart_fderiv_bound (R := 4*r) (M := M*(4*r)^2) hr
      (fun z hz ↦ ha z (ball_subset_ball hrR hz)) (fun w hw ↦ (hb w (ball_subset_ball hrR hw)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp hw).le 2) hM))
      (z := z) (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt (by linarith)))
    apply H.trans
    rw [div_le_iff₀ hr]
    nlinarith [mul_le_mul_of_nonneg_right hMr hr.le,mul_nonneg hM hr.le]
  have hL : LipschitzOnWith (1/2:NNReal) e (closedBall 0 r) :=
    (convex_closedBall (0:E) r).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun z hz ↦ (ha z (hsub hz)).differentiableAt) (fun z hz ↦ by exact_mod_cast hd z hz)
  have he (y z : E) : T y z=z ↔ F (y,z)=0 := by
    change y-e z=z ↔ z+e z-y=0
    rw [sub_eq_iff_eq_add,sub_eq_zero,eq_comm]
  obtain ⟨I,hI⟩ := analytic_stationary_graph (U := U) isOpen_ball (show 0 ≤ r/2 by positivity)
    (show r/2 < r by linarith) T F (by norm_num : (1/2:NNReal) < 1)
    (fun y _ ↦ by
      apply LipschitzOnWith.of_dist_le_mul
      intro a ha b hb
      simpa only [T,dist_sub_left] using hL.dist_le_mul a ha b hb)
    (fun y hy z hz ↦ by
      apply (norm_sub_le ..).trans
      have hh := (hb z (hsub hz)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (mem_closedBall_zero_iff.mp hz) 2) hM)
      nlinarith [mem_ball_zero_iff.mp hy,mul_le_mul_of_nonneg_right hMr hr.le])
    (fun y _ z _ ↦ he y z)
    (fun _ _ z hz ↦ (analyticAt_snd.add ((ha _ (hsub (ball_subset_closedBall hz))).comp analyticAt_snd)).sub analyticAt_fst)
    (fun y _ z hz _ ↦ by
      let L := fderiv ℂ F (y,z) ∘L ContinuousLinearMap.inr ℂ E E
      have heq (v : E) : L v = v + fderiv ℂ e z v := by
        have h := ((ContinuousLinearMap.snd ℂ E E).hasFDerivAt (x := (y,z))).add (((ha _ (hsub (ball_subset_closedBall hz))).differentiableAt.hasFDerivAt).comp
          (y,z) ((ContinuousLinearMap.snd ℂ E E).hasFDerivAt (x := (y,z))))
        have h' := (h.sub ((ContinuousLinearMap.fst ℂ E E).hasFDerivAt (x := (y,z)))).fderiv
        change fderiv ℂ (fun p : E × E ↦ p.2+e p.2-p.1) (y,z) (0,v) = _
        change fderiv ℂ (fun p : E × E ↦ p.2+e p.2-p.1) (y,z) = _ at h'
        rw [h']; simp
      have hi : Function.Injective L := by
        apply (LinearMap.ker_eq_bot).mp
        rw [LinearMap.ker_eq_bot']
        intro v hv
        change L v=0 at hv
        rw [heq] at hv
        have hh : v = -(fderiv ℂ e z v) := eq_neg_of_add_eq_zero_left hv
        have ht := ((fderiv ℂ e z).le_opNorm v).trans (mul_le_mul_of_nonneg_right
          (hd _ (ball_subset_closedBall hz)) (norm_nonneg v))
        have hn := congrArg norm hh
        rw [norm_neg] at hn
        exact norm_eq_zero.mp (by linarith [norm_nonneg v])
      exact ⟨(LinearEquiv.ofInjectiveEndo L.toLinearMap hi).toContinuousLinearEquiv,rfl⟩)
  refine ⟨I,fun y hy ↦ ?_⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hI y hy
  exact ⟨h₁,sub_eq_zero.mp h₂,h₃,fun z hz he ↦ h₄ z hz (sub_eq_zero.mpr he)⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
