import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.MovingRealWindow

/-! Continuity of the displaced critical direction and persistence of every shallow-jet
inequality after enlarging its constant. The angular derivative remains exactly zero. -/

noncomputable section

open Set Metric Filter Polynomial
open scoped Topology ContDiff
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private abbrev Plane := Fin 2 → ℝ

private theorem fixed_vertex_jets_continuousAt {f : Plane → ℝ} {x e n : Plane}
    (hf : AnalyticAt ℝ f x) (he : ‖e‖ ≤ 1) (hn : ‖n‖ ≤ 1) (k : ℕ) :
    ContinuousAt (vertexJets f e n k) x := by
  have ht := hf.contDiffAt.continuousAt_iteratedFDeriv (by simp : (k : WithTop ℕ∞) ≤ ω)
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨r, hr, h⟩ := Metric.continuousAt_iff.mp ht ε hε
  refine ⟨r, hr, fun y hy ↦ ?_⟩
  rw [dist_eq_norm, vertexJets, vertexJets, ← vertexRows_sub]
  exact (vertexRows_norm he hn _).trans_lt (by simpa only [dist_eq_norm] using h hy)

theorem movingRealRows_continuousAt {f : Plane → ℝ} {x : Plane} (hf : AnalyticAt ℝ f x) :
    ContinuousAt (movingRealRows f) x := by
  change ContinuousAt (fun y ↦ movingRealRows f y) x
  simp_rw [movingRealRows, vertex_output_rows]
  have h (k : ℕ) := fixed_vertex_jets_continuousAt hf
    (by simp [Pi.norm_single] : ‖Pi.single (0 : Fin 2) (1 : ℝ)‖ ≤ 1)
    (by simp [Pi.norm_single] : ‖Pi.single (1 : Fin 2) (1 : ℝ)‖ ≤ 1) k
  exact (h 2).prodMk ((h 3).prodMk (h 4))

theorem movingRealAxis_continuousAt {f : Plane → ℝ} {e x : Plane} {c w : ℝ}
    (hf : AnalyticAt ℝ f x) (he : e 0 ^ 2 + e 1 ^ 2 = 1) (hc : 0 < c)
    (hw : 0 < w) (hw₁ : w ≤ 1)
    (hchart : ∀ᶠ y in 𝓝 x, AngularChart c w (vertexJets f e (vertexNormal e) 4 y)) :
    ContinuousAt (movingRealAxis f e c w) x := by
  let Q := vertexJets f e (vertexNormal e) 4
  have hQ : ContinuousAt Q x := fixed_vertex_jets_continuousAt hf
    (vertexFrame_norm he).1 (vertexFrame_norm he).2 4
  have hK : 0 < 20 / c := by positivity
  have hs : ContinuousAt (wellAngle f e c w) x := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hchart, Metric.tendsto_nhds.mp hQ (ε / (20 / c)) (div_pos hε hK)] with y hy hdist
    rw [Real.dist_eq]
    exact (selectedAngularSlope_lipschitz hw hw₁ hc hchart.self_of_nhds hy).trans_lt
      ((lt_div_iff₀' hK).mp (by simpa only [dist_eq_norm] using hdist))
  unfold movingRealAxis wellAxis
  fun_prop (disch := positivity)

private theorem critical_at_chart {f : Plane → ℝ} {e x : Plane} {c w : ℝ}
    (hf : AnalyticAt ℝ f x) (hc : 0 < c) (hw : 0 < w)
    (h : AngularChart c w (vertexJets f e (vertexNormal e) 4 x)) :
    let q := (movingRealRows f x).2.2
    let u := movingRealAxis f e c w x
    quarticSlopePoly q ≠ 0 ∧ quarticAngularDerivative q (u 0) (u 1) = 0 := by
  intro q u
  let p := vertexJets f e (vertexNormal e) 4 x
  let s := wellAngle f e c w x
  obtain ⟨hs, hz, _⟩ := selectedAngularSlope_spec hw hc h
  have hs' (z : ℝ) := wellAxis_quartic_stationarity hf e z
  change ∀ z, quarticAngularDerivative q (wellAxis e z 0) (wellAxis e z 1) =
    ((Real.sqrt (1 + z ^ 2))⁻¹) ^ 4 * angularQuarticSlope p z at hs'
  refine ⟨?_, (hs' s).trans (mul_eq_zero_of_right _ hz)⟩
  intro hzero
  have hz' : angularQuarticSlope p = fun _ ↦ 0 := by
    funext z
    have H := hs' z
    rw [angular_derivative_zero_of_poly hzero] at H
    exact (mul_eq_zero.mp H.symm).resolve_left (by positivity)
  have hh := angularQuarticSlope_deriv p s
  rw [hz'] at hh
  have hcurv : c ≤ angularQuarticCurvature p s := h.1 _ hs
  rw [hh.unique (hasDerivAt_const s (0 : ℝ))] at hcurv
  exact hc.not_ge hcurv

private theorem continuousAt_coeff_mul {Ω : Type*} [TopologicalSpace Ω] {x : Ω}
    {f g : Ω → ℝ[X]} (hf : ∀ k, ContinuousAt (fun z ↦ (f z).coeff k) x)
    (hg : ∀ k, ContinuousAt (fun z ↦ (g z).coeff k) x) (k : ℕ) :
    ContinuousAt (fun z ↦ (f z * g z).coeff k) x := by
  simp only [coeff_mul]
  exact tendsto_finsetSum _ fun i _ ↦ (hf i.1).mul (hg i.2)

private theorem continuousAt_linear_power {Ω : Type*} [TopologicalSpace Ω] {x : Ω}
    {a b : Ω → ℝ} (ha : ContinuousAt a x) (hb : ContinuousAt b x) (n k : ℕ) :
    ContinuousAt (fun z ↦ ((C (a z) + C (b z) * X) ^ n).coeff k) x := by
  induction n generalizing k with
  | zero => simp only [pow_zero]; exact continuousAt_const
  | succ n ih =>
    simp only [pow_succ]
    apply continuousAt_coeff_mul ih
    intro j
    simp only [coeff_add, coeff_C, coeff_C_mul]
    by_cases hj : j = 0
    · subst j
      simpa only [eq_self, ite_true, coeff_X_zero, mul_zero, add_zero] using ha
    · simp only [hj, ↓reduceIte, zero_add]
      fun_prop

theorem continuousAt_frame_row {Ω : Type*} [TopologicalSpace Ω] {x : Ω}
    (n : ℕ) {u : Ω → Plane} {p : Ω → Fin (n + 1) → ℝ} (hu : ContinuousAt u x)
    (hp : ContinuousAt p x) :
    ContinuousAt (fun z ↦ (binaryFormChange n (vertexNormal (u z) 0) (u z 0)
      (vertexNormal (u z) 1) (u z 1)).mulVec (p z)) x := by
  apply continuousAt_pi.mpr
  intro i
  simp only [Matrix.mulVec, dotProduct]
  apply tendsto_finsetSum
  intro k _
  apply ContinuousAt.mul _ ((continuous_apply k).continuousAt.comp hp)
  apply continuousAt_coeff_mul
  · exact continuousAt_linear_power ((continuous_apply 0).continuousAt.comp hu)
      ((continuous_apply 1).continuousAt.comp hu) _
  · exact continuousAt_linear_power ((continuous_apply 1).continuousAt.comp hu).neg
      ((continuous_apply 0).continuousAt.comp hu) _

theorem measuredTransverseMinimum_continuousAt {Ω : Type*} [TopologicalSpace Ω] {x : Ω}
    {u : Ω → Plane} {q : Ω → BinaryJetBlocks} (hu : ContinuousAt u x)
    (hq : ContinuousAt q x) (R : ℝ) :
    ContinuousAt (fun y ↦ measuredTransverseMinimum (u y) (q y) R) x := by
  have hc := continuousAt_frame_row 3 hu hq.snd.fst
  have hd := continuousAt_frame_row 4 hu hq.snd.snd
  apply ContinuousAt.add ((continuous_apply 0).continuousAt.comp (continuousAt_frame_row 2 hu hq.fst))
  apply (vertex_transverse_offset_continuous R).continuousAt.comp
  apply continuousAt_pi.mpr
  intro i
  fin_cases i
  exacts [continuousAt_pi.mp hc 0, continuousAt_pi.mp hc 1, continuousAt_pi.mp hd 0,
    continuousAt_pi.mp hd 1, continuousAt_pi.mp hd 2]

private theorem moving_slope_continuousAt {f : Plane → ℝ} {x : Plane} (hf : AnalyticAt ℝ f x) :
    ContinuousAt (slopeCoefficients f) x := by
  apply continuousAt_pi.mpr
  intro i
  exact ((hf.contDiffAt (n := 2)).continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const

private theorem eventually_le_margin {v : Plane → ℝ} {x : Plane} {a b : ℝ}
    (hv : ContinuousAt v x) (h : v x ≤ a) (hlt : a < b) :
    ∀ᶠ y in 𝓝 x, v y ≤ b :=
  (hv.eventually_lt_const (h.trans_lt hlt)).mono fun _ hy ↦ hy.le

set_option maxHeartbeats 600000 in
/-- All positive-width shallow jet bounds persist in the displaced critical frame.
Increasing each of the constants by one accommodates an arbitrarily small displacement. -/
theorem movingRealWindow_shallow_near {f : Plane → ℝ} {x e : Plane} {c w D B τ : ℝ}
    (hf : ∀ᶠ y in 𝓝 x, AnalyticAt ℝ f y) (he : e 0 ^ 2 + e 1 ^ 2 = 1)
    (hc : 0 < c) (hw : 0 < w) (hw₁ : w ≤ 1) (hτ : 0 < τ)
    (hchart : ∀ᶠ y in 𝓝 x, AngularChart c w (vertexJets f e (vertexNormal e) 4 y))
    (h : ShallowOutputWindows (movingRealRows f x) (slopeCoefficients f x)
      (movingRealAxis f e c w x) D B τ) :
    ∀ᶠ y in 𝓝 x, ShallowOutputWindows (movingRealRows f y) (slopeCoefficients f y)
      (movingRealAxis f e c w y) (D + 1) (B + 1) τ := by
  let q := movingRealRows f
  let u := movingRealAxis f e c w
  let g := slopeCoefficients f
  have hq : ContinuousAt q x := movingRealRows_continuousAt hf.self_of_nhds
  have hu : ContinuousAt u x := movingRealAxis_continuousAt hf.self_of_nhds he hc hw hw₁ hchart
  have hg : ContinuousAt g x := moving_slope_continuousAt hf.self_of_nhds
  have h₂ : ContinuousAt (fun y ↦ transverseOutputQuadratic (u y) (q y).1) x :=
    continuousAt_frame_row 2 hu hq.fst
  have hqk (i : Fin 3) : ContinuousAt
      (fun y ↦ |transverseOutputQuadratic (u y) (q y).1 i|) x :=
    ((continuous_apply i).continuousAt.comp h₂).abs
  have hu' (i : Fin 2) := continuousAt_pi.mp hu i
  have hg' (i : Fin 2) := continuousAt_pi.mp hg i
  have h₄' (i : Fin 5) := continuousAt_pi.mp hq.snd.snd i
  have h₃' (i : Fin 4) := continuousAt_pi.mp hq.snd.fst i
  have ha : ContinuousAt (fun y ↦ |binaryQuarticValue (q y).2.2 (u y 0) (u y 1)|) x := by
    exact ((((((h₄' 0).mul ((hu' 0).pow 4)).add
      (((h₄' 1).mul ((hu' 0).pow 3)).mul (hu' 1))).add
      (((h₄' 2).mul ((hu' 0).pow 2)).mul ((hu' 1).pow 2))).add
      (((h₄' 3).mul (hu' 0)).mul ((hu' 1).pow 3))).add
      ((h₄' 4).mul ((hu' 1).pow 4))).abs
  have hb : ContinuousAt (fun y ↦ |binaryCubicValue (q y).2.1 (u y 0) (u y 1)|) x := by
    exact (((((h₃' 0).mul ((hu' 0).pow 3)).add
      (((h₃' 1).mul ((hu' 0).pow 2)).mul (hu' 1))).add
      (((h₃' 2).mul (hu' 0)).mul ((hu' 1).pow 2))).add
      ((h₃' 3).mul ((hu' 1).pow 3))).abs
  have hweak : ContinuousAt (fun y ↦ |vertexDot (u y) (g y)|) x := by
    exact (((hu' 0).mul (hg' 0)).add ((hu' 1).mul (hg' 1))).abs
  have hnormal : ContinuousAt (fun y ↦ |vertexDot (vertexNormal (u y)) (g y)|) x := by
    exact (((hu' 1).neg.mul (hg' 0)).add ((hu' 0).mul (hg' 1))).abs
  have ht : B * τ ^ 2 < (B + 1) * τ ^ 2 := by nlinarith only [sq_pos_of_pos hτ]
  have ht' : (B + 1) * τ < (B + 1 + 1) * τ := by linarith
  obtain ⟨hb₀, hb₁, hb₂⟩ := (transverse_hessian_window_iff ..).mp h.quadratic
  filter_upwards [hf, hchart, eventually_le_margin hq.snd.snd.norm h.quartic_bound (lt_add_one D),
    eventually_le_margin ha h.depth ht, eventually_le_margin hb h.pure_cubic ht,
    eventually_le_margin (hqk 0) hb₀ (lt_add_one D), eventually_le_margin (hqk 1) hb₁ ht',
    eventually_le_margin (hqk 2) hb₂ ht, eventually_le_margin hweak h.weak_slope ht,
    eventually_le_margin hnormal h.normal_slope ht'] with y hy hchy h₄ h₀ hcubic h₁ h₂ h₃ hs hn
  obtain ⟨hnz, hstat⟩ := critical_at_chart hy hc hw hchy
  exact ⟨h₄, wellAxis_unit he _, hnz, hstat, h₀, hcubic,
    (transverse_hessian_window_iff ..).mpr ⟨h₁, h₂, h₃⟩, hs, hn⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
