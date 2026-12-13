import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealQuarticAxisPersistence

/-! Stationary one- and two-root neighborhoods in the coefficient space of binary
quartics. Curvature, discriminant and separation constants are fixed before the
two depth tolerances are specified. -/

noncomputable section

open Set Filter
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private abbrev Plane := Fin 2 → ℝ
private abbrev Quartic := Fin 5 → ℝ

/-- All analytic profiles with quartic coefficients in the neighborhood admit
stationary axes with the stated origin tests. -/
def RealQuarticRootNeighborhood (q₀ : Quartic) (two : Bool) : Prop :=
  ∃ κ η γ : ℝ, 0 < κ ∧ 0 < η ∧ η ≤ 1 ∧ 0 < γ ∧
    ∀ ε₁ ε₂ : ℝ, 0 < ε₁ → 0 < ε₂ →
    ∀ᶠ q in 𝓝 q₀, ∀ (f : Plane → ℝ), AnalyticAt ℝ f 0 → (movingRealRows f 0).2.2 = q →
      ∃ e : Fin 2 → Plane, (two = false → e 1 = e 0) ∧ (∀ i, NondegenerateWell f (e i) κ) ∧
        RealWellOriginRegime two (q, e) η γ ε₁ ε₂

theorem real_quartic_root_neighborhood {q₀ : Quartic} (two : Bool) (u : Fin 2 → Plane)
    (hsame : two = false → u 1 = u 0)
    (hunit : ∀ i, u i 0 ^ 2 + u i 1 ^ 2 = 1)
    (hstation : ∀ i, realQuarticAxisRow q₀ (u i) 1 = 0)
    (hcurv : ∀ i, 0 < 2 * realQuarticAxisRow q₀ (u i) 2 - 4 * realQuarticAxisRow q₀ (u i) 0)
    (hroot : ∀ i, binaryQuarticValue q₀ (u i 0) (u i 1) = 0)
    (hone : two = false → 0 < realWellQuarticTests (q₀, u) 1 ∧ 0 < realWellQuarticTests (q₀, u) 2)
    (htwo : two = true → 0 < |vertexDet (u 0) (u 1)|) :
    RealQuarticRootNeighborhood q₀ two := by
  choose k hk A hA₀ hA hwell using
    fun i ↦ real_quartic_axis_persistence (hunit i) (hstation i) (hcurv i)
  let κ := min (k 0) (k 1)
  have hκ : 0 < κ := lt_min (hk 0) (hk 1)
  have hκk (i : Fin 2) : κ ≤ k i := by
    fin_cases i
    · exact min_le_left ..
    · exact min_le_right ..
  let s (i : Fin 2) := if two then i else 0
  let e (q : Quartic) (i : Fin 2) := A (s i) q
  have he₀ : e q₀ = u := by
    ext1 i
    rw [show e q₀ i = u (s i) from hA₀ (s i)]
    cases two
    · fin_cases i
      · rfl
      · exact (hsame rfl).symm
    · rfl
  have he : ContinuousAt e q₀ := continuousAt_pi.mpr fun i ↦ hA (s i)
  have heq (q) (ht : two = false) : e q 1 = e q 0 := by simp [e, s, ht]
  have hW : ∀ᶠ q in 𝓝 q₀, ∀ (f : Plane → ℝ), AnalyticAt ℝ f 0 → (movingRealRows f 0).2.2 = q →
      ∀ i, NondegenerateWell f (e q i) κ := by
    filter_upwards [hwell 0, hwell 1] with q H₀ H₁
    intro f hf hq i
    have H (j : Fin 2) : NondegenerateWell f (A j q) (k j) := by
      fin_cases j
      · exact H₀ f hf hq
      · exact H₁ f hf hq
    obtain ⟨hu, hz, hc⟩ := H (s i)
    exact ⟨hu, hz, (mul_le_mul_of_nonneg_left (hκk (s i)) (by norm_num : (0 : ℝ) ≤ 3)).trans hc⟩
  let v (q : Quartic) := realWellQuarticTests (q, e q)
  have hv : ContinuousAt v q₀ := realWellQuarticTests_continuous.continuousAt.comp
    (continuousAt_id.prodMk he)
  have hvj (j : Fin 5) := continuousAt_pi.mp hv j
  have hv₀ : v q₀ = realWellQuarticTests (q₀, u) := by simp only [v, he₀]
  have hd₀ : v q₀ 0 = 0 := by rw [hv₀]; change |binaryQuarticValue q₀ (u 0 0) (u 0 1)| = 0; simp [hroot]
  have hd₄ : v q₀ 4 = 0 := by
    rw [hv₀]
    change |binaryQuarticValue q₀ (u 0 0) (u 0 1)| + |binaryQuarticValue q₀ (u 1 0) (u 1 1)| = 0
    simp [hroot]
  cases two
  · obtain ⟨h₁, h₂⟩ := hone rfl
    rw [← hv₀] at h₁ h₂
    let η := min 1 (min (v q₀ 1 / 4) (v q₀ 2 / 16))
    have hη : 0 < η := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
    have hη₁ : η ≤ 1 := min_le_left ..
    have ha : η ≤ v q₀ 1 / 4 := (min_le_right ..).trans (min_le_left ..)
    have hb : η ≤ v q₀ 2 / 16 := (min_le_right ..).trans (min_le_right ..)
    have hη₂ : η ^ 2 ≤ η := by nlinarith only [mul_nonneg hη.le (sub_nonneg.mpr hη₁)]
    refine ⟨κ, η, 1, hκ, hη, hη₁, zero_lt_one, ?_⟩
    intro ε₁ ε₂ hε₁ hε₂
    filter_upwards [hW, (hvj 0).eventually_lt_const (show v q₀ 0 < ε₁/2 by rw [hd₀]; positivity),
      (hvj 1).eventually_const_lt (show 2*η < v q₀ 1 by linarith),
      (hvj 2).eventually_const_lt (show 8*η^2 < v q₀ 2 by linarith)] with q H h₀ h₁ h₂
    intro f hf hq
    exact ⟨e q, heq q, H f hf hq, h₀.le, h₁.le, h₂.le⟩
  · have h₃ : 0 < v q₀ 3 := by rw [hv₀]; exact htwo rfl
    let γ := v q₀ 3 / 4
    have hγ : 0 < γ := by dsimp [γ]; positivity
    refine ⟨κ, 1, γ, hκ, zero_lt_one, le_rfl, hγ, ?_⟩
    intro ε₁ ε₂ hε₁ hε₂
    filter_upwards [hW, (hvj 4).eventually_lt_const (show v q₀ 4 < ε₂/2 by rw [hd₄]; positivity),
      (hvj 3).eventually_const_lt (show 2 * γ < v q₀ 3 by dsimp [γ]; linarith)] with q H h₄ h₃
    intro f hf hq
    exact ⟨e q, heq q, H f hf hq, h₃.le, h₄.le⟩

/-- Ball formulation for applying the neighborhood directly to an actual analytic
profile, without introducing a second name for its quartic row. -/
theorem RealQuarticRootNeighborhood.ball {q₀ : Quartic} {two : Bool}
    (h : RealQuarticRootNeighborhood q₀ two) :
    ∃ κ η γ : ℝ, 0 < κ ∧ 0 < η ∧ η ≤ 1 ∧ 0 < γ ∧
      ∀ ε₁ ε₂ : ℝ, 0 < ε₁ → 0 < ε₂ → ∃ R > 0, ∀ (f : Plane → ℝ), AnalyticAt ℝ f 0 →
        ‖(movingRealRows f 0).2.2 - q₀‖ < R → ∃ e : Fin 2 → Plane,
          (two = false → e 1 = e 0) ∧ (∀ i, NondegenerateWell f (e i) κ) ∧
          RealWellOriginRegime two ((movingRealRows f 0).2.2, e) η γ ε₁ ε₂ := by
  obtain ⟨κ, η, γ, hκ, hη, hη₁, hγ, H⟩ := h
  refine ⟨κ, η, γ, hκ, hη, hη₁, hγ, ?_⟩
  intro ε₁ ε₂ h₁ h₂
  obtain ⟨R, hR, hU⟩ := Metric.eventually_nhds_iff.mp (H ε₁ ε₂ h₁ h₂)
  exact ⟨R, hR, fun f hf hq ↦ hU (by simpa only [dist_eq_norm] using hq) f hf rfl⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
