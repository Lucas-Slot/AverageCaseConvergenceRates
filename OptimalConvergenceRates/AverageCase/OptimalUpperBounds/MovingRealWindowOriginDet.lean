import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.MovingRealWindowQuarticTests

/-! The origin regime bounds the determinant of the two linearized center equations. -/

noncomputable section

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private abbrev Plane := Fin 2 → ℝ

theorem RealWellOriginRegime.mono_depth {two : Bool} {z : RealWellQuarticData} {η γ a b A B : ℝ}
    (h : RealWellOriginRegime two z η γ a b) (ha : a ≤ A) (hb : b ≤ B) :
    RealWellOriginRegime two z η γ A B := by
  cases two
  · exact ⟨h.1.trans (by linarith), h.2⟩
  · exact ⟨h.1, h.2.trans (by linarith)⟩

theorem realWellOrigin_linear_det {f : Plane → ℝ} {e : Fin 2 → Plane} {two : Bool}
    {κ η γ ε₁ ε₂ : ℝ} (hf : AnalyticAt ℝ f 0) (hκ : 0 < κ) (hγ : 0 < γ)
    (hsame : two = false → e 1 = e 0) (hwell : ∀ i, NondegenerateWell f (e i) κ)
    (h₁ : ε₁ ≤ κ / 2) (h₂ : ε₂ ≤ κ / 2)
    (h : RealWellOriginRegime two ((movingRealRows f 0).2.2, e) η γ ε₁ ε₂) :
    min κ (κ ^ 2 * γ) ≤ |vertexDet (wellLinearRow (realWindowProjection two 0) f (e 0))
      (wellLinearRow (realWindowProjection two 1) f (e 1))| := by
  let q := (movingRealRows f 0).2.2
  let d (i : Fin 2) := |binaryQuarticValue q (e i 0) (e i 1)|
  let r (i : Fin 2) := vertexJets f (e i) (vertexNormal (e i)) 4 0
  have he (i : Fin 2) : r i 0 = binaryQuarticValue q (e i 0) (e i 1) := by
    simpa [r, q, movingRealRows, binaryQuarticValue] using
      vertex_output_quartic hf (e i) (vertexNormal (e i)) 1 0
  have hh (i : Fin 2) (hd : d i ≤ κ / 4) : κ ≤ |2 * r i 2| := by
    have hz : |r i 0| ≤ κ / 4 := (congrArg abs (he i)).le.trans hd
    have hc : 3 * κ ≤ 2 * r i 2 - 4 * r i 0 := (hwell i).2.2
    exact (by linarith only [hκ, hc, (abs_le.mp hz).1] : κ ≤ 2 * r i 2).trans (le_abs_self _)
  cases two
  · have hb : d 0 ≤ ε₁ / 2 := h.1
    have hm := hh 0 (hb.trans (by linarith only [h₁]))
    change min κ (κ ^ 2 * γ) ≤ |vertexDet (wellLinearRow false f (e 0)) (wellLinearRow true f (e 1))|
    rw [hsame rfl]
    have swap (u v : Plane) : |vertexDet u v| = |vertexDet v u| := by
      rw [show vertexDet u v = -vertexDet v u by unfold vertexDet; ring, abs_neg]
    rw [swap, one_well_vertex_det (hwell 0).1]
    exact (min_le_left ..).trans hm
  · have hs : 2 * γ ≤ |vertexDet (e 0) (e 1)| := h.1
    have hb : d 0 + d 1 ≤ ε₂ / 2 := h.2
    have h₀ := hh 0 (by linarith only [hb, h₂, (abs_nonneg _ : 0 ≤ d 1)])
    have h₁ := hh 1 (by linarith only [hb, h₂, (abs_nonneg _ : 0 ≤ d 0)])
    change min κ (κ ^ 2 * γ) ≤ |vertexDet (wellLinearRow false f (e 0)) (wellLinearRow false f (e 1))|
    rw [two_well_vertex_det, abs_mul, abs_mul]
    apply (min_le_right ..).trans
    rw [sq]
    exact mul_le_mul (mul_le_mul h₀ h₁ hκ.le (abs_nonneg _)) (by linarith only [hs, hγ])
      hγ.le (mul_nonneg (abs_nonneg _) (abs_nonneg _))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
