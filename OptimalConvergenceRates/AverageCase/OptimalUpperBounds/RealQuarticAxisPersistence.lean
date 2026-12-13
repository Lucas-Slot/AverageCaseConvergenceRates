import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.MovingRealWindowQuarticTests
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.QuarticCriticalAxes

/-! A nondegenerate limiting quartic axis determines a stationary unit axis for every
nearby quartic. Its transverse curvature retains a positive lower bound. -/

noncomputable section

open Set Filter
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private abbrev Plane := Fin 2 → ℝ
private abbrev Quartic := Fin 5 → ℝ

/-- Coefficients in the positively oriented orthonormal frame of a unit axis, indexed
by the exponent of the normal variable. -/
def realQuarticAxisRow (q : Quartic) (e : Plane) (i : Fin 5) : ℝ :=
  (binaryFormChange 4 (vertexNormal e 0) (e 0) (vertexNormal e 1) (e 1)).mulVec q i.rev

theorem continuousAt_realQuarticAxisRow {Ω : Type*} [TopologicalSpace Ω] {x : Ω}
    {e : Ω → Plane} {q : Ω → Quartic} (he : ContinuousAt e x) (hq : ContinuousAt q x) :
    ContinuousAt (fun z ↦ realQuarticAxisRow (q z) (e z)) x :=
  continuousAt_pi.mpr fun i ↦ continuousAt_pi.mp (continuousAt_frame_row 4 he hq) i.rev

theorem realQuarticAxisRow_actual {f : Plane → ℝ} {x : Plane} (hf : AnalyticAt ℝ f x)
    (e : Plane) :
    realQuarticAxisRow (movingRealRows f x).2.2 e = vertexJets f e (vertexNormal e) 4 x := by
  funext i
  unfold realQuarticAxisRow movingRealRows
  rw [vertex_output_rows]
  simpa only [Fin.rev_rev] using congrFun (vertex_frame_binary_change hf e (vertexNormal e) 4) i.rev

private theorem angular_stationary_axis {f : Plane → ℝ} (hf : AnalyticAt ℝ f 0)
    (e : Plane) (s : ℝ) (hs : angularQuarticSlope (vertexJets f e (vertexNormal e) 4 0) s = 0) :
    vertexJets f (wellAxis e s) (vertexNormal (wellAxis e s)) 4 0 1 = 0 := by
  have H := wellAxis_quartic_stationarity hf e s
  rw [hs, mul_zero] at H
  have H' := wellAxis_quartic_stationarity hf (wellAxis e s) 0
  have hbase (u : Plane) : wellAxis u 0 = u := by simp [wellAxis]
  rw [hbase] at H'
  simpa [angularQuarticSlope] using H'.symm.trans H

/-- The selected axis depends only on the nearby quartic and is continuous at the
limiting coefficient vector. At each actual analytic profile it is a stationary well. -/
theorem real_quartic_axis_persistence {q₀ : Quartic} {e : Plane}
    (he : e 0 ^ 2 + e 1 ^ 2 = 1) (hstation : realQuarticAxisRow q₀ e 1 = 0)
    (hcurv : 0 < 2 * realQuarticAxisRow q₀ e 2 - 4 * realQuarticAxisRow q₀ e 0) :
    ∃ κ > 0, ∃ E : Quartic → Plane, E q₀ = e ∧ ContinuousAt E q₀ ∧
      ∀ᶠ q in 𝓝 q₀, ∀ (f : Plane → ℝ), AnalyticAt ℝ f 0 →
        (movingRealRows f 0).2.2 = q → NondegenerateWell f (E q) κ := by
  let row (q : Quartic) := realQuarticAxisRow q e
  have hrow : ContinuousAt row q₀ := continuousAt_realQuarticAxisRow continuousAt_const continuousAt_id
  have hj (i : Fin 5) := continuousAt_pi.mp hrow i
  let D := 2 * row q₀ 2 - 4 * row q₀ 0
  let c := D / 4
  have hc : 0 < c := div_pos hcurv (by norm_num)
  let M := ‖row q₀‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  let r := min 1 (c / (34 * M))
  have hr : 0 < r := lt_min zero_lt_one (by positivity)
  have hr₁ : r ≤ 1 := min_le_left ..
  have hstep : 34 * M * r ≤ c := by
    rw [mul_comm (34 * M)]
    exact (le_div_iff₀ (by positivity : 0 < 34*M)).mp (min_le_right .. : r ≤ c/(34*M))
  have hdiff : ContinuousAt (fun q ↦ 2 * row q 2 - 4 * row q 0) q₀ :=
    (continuousAt_const.mul (hj 2)).sub (continuousAt_const.mul (hj 0))
  have h₁ : |row q₀ 1| = 0 := by rw [show row q₀ 1 = 0 from hstation, abs_zero]
  have hchart : ∀ᶠ q in 𝓝 q₀, AngularChart c r (row q) := by
    filter_upwards [hrow.norm.eventually_lt_const (show ‖row q₀‖ < M by dsimp [M]; linarith),
      hdiff.eventually_const_lt (show 2*c < D by dsimp [c]; linarith [show 0 < D from hcurv]),
      (hj 1).abs.eventually_lt_const (show |row q₀ 1| < c*r by rw [h₁]; positivity)] with q H H' H₁
    exact angularChart_of_coefficients H.le hr₁ hstep H'.le H₁.le
  let s (q : Quartic) := selectedAngularSlope c r (row q)
  have hzero : s q₀ = 0 := by
    have H := (selectedAngularSlope_spec hr hc hchart.self_of_nhds).2.2.1
    rw [h₁] at H
    exact abs_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right H hc) (abs_nonneg _))
  have hs : Tendsto s (𝓝 q₀) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hchart, (hj 1).abs.eventually_lt_const
      (show |row q₀ 1| < c * ε by rw [h₁]; positivity)] with q H H'
    simpa only [Real.dist_eq, sub_zero] using
      (mul_lt_mul_iff_right₀ hc).mp ((selectedAngularSlope_spec hr hc H).2.2.1.trans_lt H')
  let E (q : Quartic) := wellAxis e (s q)
  have hE₀ : E q₀ = e := by simp [E, hzero, wellAxis]
  have hE : ContinuousAt E q₀ := by
    have hsC : ContinuousAt s q₀ := by
      change Tendsto s (𝓝 q₀) (𝓝 (s q₀))
      rwa [hzero]
    have H : ContinuousAt (wellAxis e) (s q₀) := by
      rw [hzero]
      unfold wellAxis
      fun_prop (disch := norm_num)
    exact H.comp hsC
  have hrE := continuousAt_realQuarticAxisRow hE (continuousAt_id (x := q₀))
  have hC : ContinuousAt (fun q ↦ 2 * realQuarticAxisRow q (E q) 2 -
      4 * realQuarticAxisRow q (E q) 0) q₀ :=
    (continuousAt_const.mul (continuousAt_pi.mp hrE 2)).sub
      (continuousAt_const.mul (continuousAt_pi.mp hrE 0))
  refine ⟨c, hc, E, hE₀, hE, ?_⟩
  filter_upwards [hchart, hC.eventually_const_lt (show 3*c < _ by
    change 3*c < 2 * realQuarticAxisRow q₀ (E q₀) 2 - 4 * realQuarticAxisRow q₀ (E q₀) 0
    rw [hE₀]; change 3 * (D / 4) < D; linarith [show 0 < D from hcurv])] with q hq hCq
  intro f hf hactual
  have ha (u : Plane) : realQuarticAxisRow q u = vertexJets f u (vertexNormal u) 4 0 := by
    rw [← hactual]; exact realQuarticAxisRow_actual hf u
  have hz := (selectedAngularSlope_spec hr hc hq).2.1
  change angularQuarticSlope (realQuarticAxisRow q e) (s q) = 0 at hz
  rw [ha e] at hz
  change 3*c < 2 * realQuarticAxisRow q (E q) 2 - 4 * realQuarticAxisRow q (E q) 0 at hCq
  rw [ha (E q)] at hCq
  exact ⟨wellAxis_unit he _, angular_stationary_axis hf e _ hz, hCq.le⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
