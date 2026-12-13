import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.MovingRealWindowStability

/-! # Shrinking disks about a selected real-well vertex

On the entire shrinking disk the shallow bounds hold in the moving critical direction.
The two vertex rows cost the disk radius, and the reciprocal height varies by at most
a factor of two. -/

noncomputable section

open Set Metric Filter
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private abbrev Plane := Fin 2 → ℝ

/-- At the vertex supplied by the two center equations, the same sampled profile satisfies
both window tests at every point of each sufficiently small disk. The first equation is the
transverse cubic of the shallow well. The other equation is its projection for a single
well and the transverse cubic of the second well for two separated wells. -/
theorem movingRealWindow_shrinking_disk (two : Bool) {f : Plane → ℝ} {e v x : Plane}
    {c w D B τ s P T R : ℝ} (hc : 0 < c) (hw : 0 < w) (hw₁ : w ≤ 1) (hτ : 0 < τ)
    (hx : ‖x‖ < P) (he : e 0 ^ 2 + e 1 ^ 2 = 1) (hv : v 0 ^ 2 + v 1 ^ 2 = 1)
    (hf : ∀ y ∈ closedBall 0 P, AnalyticAt ℝ f y)
    (hD : ∀ y ∈ closedBall 0 P, ‖iteratedFDeriv ℝ 3 f y‖ ≤ D)
    (hchart : ∀ y ∈ closedBall 0 P, AngularChart c w (vertexJets f e (vertexNormal e) 4 y))
    (hchart' : two = true → ∀ y ∈ closedBall 0 P, AngularChart c w (vertexJets f v (vertexNormal v) 4 y))
    (hsel : ∀ {d : ℝ}, d ≤ 1 → ∀ y ∈ closedBall x d, y ∈ closedBall 0 P ∧
      |wellMixed f e c w y| ≤ T * d ∧
      (if two then |wellMixed f v c w y| else |wellProjection f e c w y|) ≤ T * d)
    (hdet : two = true → s < |vertexDet (movingRealAxis f e c w x) (movingRealAxis f v c w x)|)
    (hbase : ShallowOutputWindows (movingRealRows f x) (slopeCoefficients f x)
      (movingRealAxis f e c w x) D B τ) :
    ∃ r > 0, ∀ {d : ℝ}, d ≤ r → ∀ y ∈ closedBall x d,
      let q := movingRealRows f y
      let u := movingRealAxis f e c w y
      ShallowOutputWindows q (slopeCoefficients f y) u (D + 1) (B + 1) τ ∧
        realVertexWindow two q.2.2 (movingRealSlice f y) u (D + 1) (B + 1) P τ (T * d) s ∧
        max τ |measuredTransverseMinimum u q R| ≤
          2 * max τ |measuredTransverseMinimum (movingRealAxis f e c w x) (movingRealRows f x) R| := by
  let u := movingRealAxis f e c w
  let v' := movingRealAxis f v c w
  let q := movingRealRows f
  have hdisk : ∀ᶠ y in 𝓝 x, y ∈ closedBall 0 P :=
    closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr hx)
  have hc' := hdisk.mono hchart
  have hf' := hdisk.mono hf
  have hsh := movingRealWindow_shallow_near hf' he hc hw hw₁ hτ hc' hbase
  have hu : ContinuousAt u x := movingRealAxis_continuousAt hf'.self_of_nhds he hc hw hw₁ hc'
  have hq : ContinuousAt q x := movingRealRows_continuousAt hf'.self_of_nhds
  let m (y : Plane) := max τ |measuredTransverseMinimum (u y) (q y) R|
  have hm : ContinuousAt m x := continuousAt_const.max
    (measuredTransverseMinimum_continuousAt hu hq R).abs
  have hp : 0 < m x := hτ.trans_le (le_max_left ..)
  have hs : ∀ᶠ y in 𝓝 x, m y < 2 * m x := hm.eventually_lt_const (by linarith)
  have hs' : ∀ᶠ y in 𝓝 x, two = true → s ≤ |vertexDet (u y) (v' y)| := by
    by_cases htwo : two = true
    · have hcont : ContinuousAt v' x :=
        movingRealAxis_continuousAt hf'.self_of_nhds hv hc hw hw₁ (hdisk.mono (hchart' htwo))
      have hdet' : ContinuousAt (fun y ↦ |vertexDet (u y) (v' y)|) x := by
        have hu₀ := continuousAt_pi.mp hu 0
        have hu₁ := continuousAt_pi.mp hu 1
        have hv₀ := continuousAt_pi.mp hcont 0
        have hv₁ := continuousAt_pi.mp hcont 1
        exact ((hu₀.mul hv₁).sub (hu₁.mul hv₀)).abs
      exact (hdet'.eventually_const_lt (hdet htwo)).mono fun _ hy _ ↦ hy.le
    · exact .of_forall fun _ h ↦ (htwo h).elim
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hsh.and (hs.and hs'))
  refine ⟨min 1 (r / 2), lt_min zero_lt_one (by positivity), ?_⟩
  intro d hd y hy q' u'
  have hy' : y ∈ ball x r :=
    mem_ball.mpr ((mem_closedBall.mp hy).trans_lt (hd.trans_lt ((min_le_right ..).trans_lt (by linarith))))
  obtain ⟨hshy, hmy, hdet'⟩ := hball hy'
  obtain ⟨hyD, hmix, hsecond⟩ := hsel (hd.trans (min_le_left ..)) y hy
  refine ⟨hshy, ?_, hmy.le⟩
  have hnorm := mem_closedBall_zero_iff.mp hyD
  have hnorm₃ := (hD y hyD).trans (lt_add_one D).le
  cases two
  · exact movingRealWindow_one (hf y hyD) he hnorm hnorm₃ hsecond hmix hshy.pure_cubic
  · exact movingRealWindow_two (hf y hyD) hv hc hw (hchart' rfl y hyD)
      hnorm hnorm₃ hmix hsecond (hdet' rfl) hshy.nonradial hshy.pure_cubic

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
