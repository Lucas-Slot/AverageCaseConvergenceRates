import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.MovingRealWindowQuarticTests

/-! Uniform persistence of the one- and two-root quartic tests under translation to the
true common center. The origin chart is stationary in the supplied axes. -/

noncomputable section

open Set Metric
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private abbrev Plane := Fin 2 → ℝ

private theorem realWellQuartic_regime_margin {D η γ ε₁ ε₂ : ℝ}
    (hη : 0 < η) (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    ∃ t > 0, ∀ {a b : RealWellQuarticData}, ‖a‖ ≤ D + 1 → ‖b - a‖ ≤ t →
      ∀ two : Bool, RealWellOriginRegime two a η γ ε₁ ε₂ →
      let v := realWellQuarticTests b
      if two then γ ≤ v 3 ∧ v 4 ≤ ε₂ else v 0 ≤ ε₁ ∧ η ≤ v 1 ∧ 4 * η ^ 2 ≤ v 2 := by
  let m := min (min (ε₁ / 2) η) (min (4 * η ^ 2) (min γ (ε₂ / 2)))
  have hm : 0 < m := by dsimp [m]; positivity
  have H := (isCompact_closedBall (0 : RealWellQuarticData) (D + 2)).uniformContinuousOn_of_continuous
    realWellQuarticTests_continuous.continuousOn
  obtain ⟨r, hr, h⟩ := Metric.uniformContinuousOn_iff.mp H m hm
  let t := min 1 (r / 2)
  have ht : 0 < t := lt_min zero_lt_one (by positivity)
  refine ⟨t, ht, ?_⟩
  intro a b ha hab two hreg v
  have hnorm : ‖b‖ ≤ D + 2 := by
    have hh := norm_sub_le b a
    have hs : ‖b‖ ≤ ‖b - a‖ + ‖a‖ := by simpa only [sub_add_cancel] using norm_add_le (b-a) a
    linarith only [hs, ha, hab.trans (min_le_left .. : t ≤ 1)]
  have hh := h b (mem_closedBall_zero_iff.mpr hnorm) a
    (mem_closedBall_zero_iff.mpr (ha.trans (by linarith : D + 1 ≤ D + 2)))
    (by rw [dist_eq_norm]; exact hab.trans_lt ((min_le_right .. : t ≤ r / 2).trans_lt (by linarith)))
  have hdiff (i : Fin 5) : |v i - realWellQuarticTests a i| ≤ m := by
    have hc := norm_le_pi_norm (realWellQuarticTests b - realWellQuarticTests a) i
    exact hc.trans (by simpa only [dist_eq_norm] using hh.le)
  have hm₀ : m ≤ ε₁ / 2 := (min_le_left ..).trans (min_le_left ..)
  have hm₁ : m ≤ η := (min_le_left ..).trans (min_le_right ..)
  have hm₂ : m ≤ 4 * η ^ 2 := (min_le_right ..).trans (min_le_left ..)
  have hm₃ : m ≤ γ := (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
  have hm₄ : m ≤ ε₂ / 2 := (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))
  cases two
  · obtain ⟨h₀, h₁, h₂⟩ := hreg
    exact ⟨by linarith only [h₀, (abs_le.mp (hdiff 0)).2, hm₀],
      by linarith only [h₁, (abs_le.mp (hdiff 1)).1, hm₁],
      by linarith only [h₂, (abs_le.mp (hdiff 2)).1, hm₂]⟩
  · obtain ⟨h₃, h₄⟩ := hreg
    exact ⟨by linarith only [h₃, (abs_le.mp (hdiff 3)).1, hm₃],
      by linarith only [h₄, (abs_le.mp (hdiff 4)).2, hm₄]⟩

/-- All input tests refer to the origin. Both the allowable fifth derivative and the
angular perturbation tolerance are uniform on the bounded coefficient set. -/
theorem movingRealVertex_regime_of_origin {K c η γ ε₁ ε₂ X : ℝ} (hK : 0 ≤ K) (hc : 0 < c)
    (hη : 0 < η) (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hX : 0 ≤ X) :
    ∃ θ > 0, ∀ {f : Plane → ℝ} {e : Fin 2 → Plane} {two : Bool} {w D T : ℝ}
      (V : MovingRealVertex f two e c w X D T) (hw : 0 < w) (hw₁ : w ≤ 1),
      ‖(movingRealRows f 0).2.2‖ ≤ K →
      (∀ i, vertexJets f (e i) (vertexNormal (e i)) 4 0 1 = 0) →
      (∀ y ∈ closedBall 0 X, ‖iteratedFDeriv ℝ 5 f y‖ ≤ θ) →
      RealWellOriginRegime two ((movingRealRows f 0).2.2, e) η γ ε₁ ε₂ →
      V.regime hw₁ η γ ε₁ ε₂ := by
  obtain ⟨t, ht, hmod⟩ := realWellQuartic_regime_margin (D := K) hη hγ hε₁ hε₂
  let θ := min t (c * t) / (X + 1)
  have hθ : 0 < θ := div_pos (lt_min ht (mul_pos hc ht)) (by linarith)
  refine ⟨θ, hθ, ?_⟩
  intro f e two w D T V hw hw₁ hbound hzero h₅ hreg
  have hsize : θ * X ≤ min t (c * t) := by
    have hh : θ * (X + 1) = min t (c * t) := div_mul_cancel₀ _ (by linarith)
    linarith only [hh, hθ]
  have hx : ‖V.point‖ ≤ X := by linarith only [V.inside]
  have hx' := mem_closedBall_zero_iff.mpr hx
  have hz : (0 : Plane) ∈ closedBall 0 X := mem_closedBall_self hX
  have hj {a b : Plane} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
      ‖vertexJets f a b 4 V.point - vertexJets f a b 4 0‖ ≤ θ * X := by
    have H := vertexJets_lipschitz (convex_closedBall 0 X) V.analytic h₅ ha hb hx' hz
    rw [sub_zero] at H
    exact H.trans (mul_le_mul_of_nonneg_left hx hθ.le)
  have hQ : ‖(movingRealRows f V.point).2.2 - (movingRealRows f 0).2.2‖ ≤ t := by
    simp only [movingRealRows, vertex_output_rows]
    exact (hj (by simp [Pi.norm_single]) (by simp [Pi.norm_single])).trans
      (hsize.trans (min_le_left ..))
  have ha (i : Fin 2) : ‖V.quarticData.2 i - e i‖ ≤ t := by
    have hunit := vertexFrame_norm (V.unit i)
    let p (x : Plane) := vertexJets f (e i) (vertexNormal (e i)) 4 x
    have hn : |p V.point 1 - p 0 1| ≤ θ * X :=
      (norm_le_pi_norm (p V.point - p 0) 1).trans (hj hunit.1 hunit.2)
    have hsl := (selectedAngularSlope_spec hw hc (V.charts i V.point hx')).2.2.1
    have hs : |wellAngle f (e i) c w V.point| ≤ t := by
      apply le_of_mul_le_mul_left _ hc
      apply hsl.trans
      have hb : |p V.point 1| ≤ θ * X := by simpa only [p, hzero i, sub_zero] using hn
      exact hb.trans (hsize.trans (min_le_right ..))
    change ‖vertexWellAxis (e i) (wellAngle f (e i) c w V.point) - e i‖ ≤ t
    rw [vertexWellAxis, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) hunit.2).trans hs
  apply (V.quarticTests_regime hw₁ η γ ε₁ ε₂).mpr
  apply hmod (a := ((movingRealRows f 0).2.2, e)) _ _ two hreg
  · apply max_le (hbound.trans (by linarith))
    exact ((pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i ↦ (vertexFrame_norm (V.unit i)).1)).trans
      (by linarith)
  · apply max_le hQ
    exact (pi_norm_le_iff_of_nonneg ht.le).mpr ha

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
