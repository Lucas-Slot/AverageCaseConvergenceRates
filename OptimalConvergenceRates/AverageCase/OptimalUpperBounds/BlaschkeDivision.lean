import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.DiskSquare
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CanonicalDecomposition
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.Deriv.Star

/-! Division of analytic disk functions by one normalized zero factor.
Both the factor and the residual have sharp maximum modulus bounds. -/

noncomputable section

open Set Metric Filter Complex
open scoped ComplexConjugate Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def blaschke (R : ℝ) (a z : ℂ) : ℂ := R * (z - a) / ((R : ℂ) ^ 2 - conj a * z)

def removeDiskZero (R : ℝ) (a : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  dslope f a z * ((R : ℂ) ^ 2 - conj a * z) / R

theorem blaschke_denominator_ne {a z : ℂ} {R : ℝ} (ha : a ∈ ball 0 R)
    (hz : z ∈ closedBall 0 R) : (R : ℂ) ^ 2 - conj a * z ≠ 0 := by
  rw [mem_ball_zero_iff] at ha
  rw [mem_closedBall_zero_iff] at hz
  have hR : 0 < R := (norm_nonneg a).trans_lt ha
  apply sub_ne_zero.mpr
  intro h
  have hn := congrArg norm h
  rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le, norm_mul, norm_conj] at hn
  nlinarith [mul_le_mul_of_nonneg_left hz (norm_nonneg a), mul_lt_mul_of_pos_right ha hR]

theorem blaschke_analytic {a : ℂ} {R : ℝ} (ha : a ∈ ball 0 R) :
    AnalyticOnNhd ℂ (blaschke R a) (closedBall 0 R) := by
  intro z hz
  exact (analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).div
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) (blaschke_denominator_ne ha hz)

theorem blaschke_norm_boundary {a z : ℂ} {R : ℝ} (ha : a ∈ ball 0 R)
    (hz : z ∈ sphere 0 R) : ‖blaschke R a z‖ = 1 := by
  have he : blaschke R a z = (canonicalFactor R a z)⁻¹ := by simp [blaschke, canonicalFactor_apply]
  rw [he, norm_inv, norm_canonicalFactor_eval_circle_eq_one ha hz, inv_one]

theorem disk_max_bound {f : ℂ → ℂ} {R M : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 R)) (hb : ∀ z ∈ sphere 0 R, ‖f z‖ ≤ M) :
    ∀ z ∈ closedBall 0 R, ‖f z‖ ≤ M := by
  intro z hz
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball 0 R) isBounded_ball
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball 0 hR.ne']
    exact hf.differentiableOn
  · rwa [frontier_ball 0 hR.ne']
  · rwa [closure_ball 0 hR.ne']

theorem blaschke_norm_le_one {a : ℂ} {R : ℝ} (ha : a ∈ ball 0 R) :
    ∀ z ∈ closedBall 0 R, ‖blaschke R a z‖ ≤ 1 :=
  disk_max_bound (pos_of_mem_ball ha) (blaschke_analytic ha)
    (fun _ hz ↦ (blaschke_norm_boundary ha hz).le)

theorem analyticAt_dslope_disk {f : ℂ → ℂ} {a z : ℂ} (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (dslope f a) z := by
  let W := {w | AnalyticAt ℂ f w}
  have hw : IsOpen W := isOpen_analyticAt ℂ f
  have hd : DifferentiableOn ℂ f W := fun w h ↦ h.differentiableAt.differentiableWithinAt
  have hs : DifferentiableOn ℂ (dslope f a) W := by
    by_cases ha : a ∈ W
    · exact (Complex.differentiableOn_dslope (hw.mem_nhds ha)).mpr hd
    · exact (differentiableOn_dslope_of_notMem ha).mpr hd
  exact hs.analyticAt (hw.mem_nhds hf)

theorem removeDiskZero_analytic {f : ℂ → ℂ} {a z : ℂ} {R : ℝ} (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (removeDiskZero R a f) z := by
  exact ((analyticAt_dslope_disk hf).mul
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id))).div_const

theorem blaschke_removeDiskZero {f : ℂ → ℂ} {a z : ℂ} {R : ℝ} (ha : a ∈ ball 0 R)
    (hf : f a = 0) (hz : z ∈ closedBall 0 R) :
    blaschke R a z * removeDiskZero R a f z = f z := by
  have hR : (R : ℂ) ≠ 0 := by exact_mod_cast (pos_of_mem_ball ha).ne'
  have H := sub_smul_dslope_of_zero hf z
  change (z-a) * dslope f a z = f z at H
  rw [← H, blaschke, removeDiskZero]
  let b := (R : ℂ) ^ 2 - conj a * z
  have hb : b ≠ 0 := blaschke_denominator_ne ha hz
  change (R * (z-a) / b) * (dslope f a z * b / R) = _
  field_simp [hb, hR]

theorem removeDiskZero_norm_le {f : ℂ → ℂ} {a : ℂ} {R M : ℝ} (ha : a ∈ ball 0 R)
    (hf : f a = 0) (han : AnalyticOnNhd ℂ f (closedBall 0 R))
    (hb : ∀ z ∈ sphere 0 R, ‖f z‖ ≤ M) :
    ∀ z ∈ closedBall 0 R, ‖removeDiskZero R a f z‖ ≤ M := by
  apply disk_max_bound (pos_of_mem_ball ha) (fun z hz ↦ removeDiskZero_analytic (han z hz))
  intro z hz
  have H := congrArg norm (blaschke_removeDiskZero ha hf (sphere_subset_closedBall hz))
  rw [norm_mul, blaschke_norm_boundary ha hz, one_mul] at H
  exact H.le.trans (hb z hz)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
