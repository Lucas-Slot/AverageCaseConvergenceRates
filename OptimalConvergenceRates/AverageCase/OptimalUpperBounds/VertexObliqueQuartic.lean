import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexCriticalAxes

/-! The actual quartic in the oblique axes has the two-well division form.
Its two odd mixed coefficients are proportional to their respective depths.
The middle coefficient inherits the angular curvature and the separation
of the two directions. -/

noncomputable section

open Set Metric Complex Polynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem vertex_quartic_from_rows {q : ℝ[X]} (hd : q.natDegree ≤ 4) :
    q=C (q.coeff 4)*X^4+C (q.coeff 3)*X^3+C (q.coeff 2)*X^2+C (q.coeff 1)*X+C (q.coeff 0) := by
  ext k
  by_cases hk : k ≤ 4
  · interval_cases k <;> simp [coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]
  · have hh := coeff_eq_zero_of_natDegree_lt (hd.trans_lt (lt_of_not_ge hk))
    simp [hh,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,show k ≠ 0 by omega,show 0 ≠ k by omega,
      show 1 ≠ k by omega,show 2 ≠ k by omega,show 3 ≠ k by omega,show 4 ≠ k by omega,
      show k ≠ 1 by omega,show k ≠ 2 by omega,show k ≠ 3 by omega,show k ≠ 4 by omega]

theorem VertexCriticalAxis.oblique {f : (Fin 2 → ℝ) → ℝ} {x u n v : Fin 2 → ℝ}
    {κ a α β γ : ℝ} (H : VertexCriticalAxis f x u n κ a) (hf : AnalyticAt ℝ f x)
    (hv : v=α • u+β • n) (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hγ : 0 ≤ γ) (hβ : γ ≤ |β|) :
    vertexPlaneJet f x u v 0 4=a ∧ vertexPlaneJet f x u v 1 3=(4*α)*a ∧
      γ^2*κ/2 ≤ vertexPlaneJet f x u v 2 2 := by
  refine ⟨(vertexPlaneJet_pure f x u v n 4).trans H.depth,?_,?_⟩
  · rw [hv,vertexPlaneJet_first,H.depth,H.stationary]
    norm_num
  · have hh := vertexJets_second_normal hf u n α β
    change vertexPlaneJet f x u (α • u+β • n) 2 2 =
      6*α^2*vertexPlaneJet f x u n 0 4+3*α*β*vertexPlaneJet f x u n 1 3+β^2*vertexPlaneJet f x u n 2 2 at hh
    rw [H.depth,H.stationary,mul_zero,add_zero] at hh
    have H' := H.curvature
    have hmid : κ/2 ≤ vertexPlaneJet f x u n 2 2 := by linarith only [H',ha]
    have hsq := pow_le_pow_left₀ hγ hβ 2
    rw [sq_abs] at hsq
    rw [hv,hh]
    nlinarith only [mul_le_mul hsq hmid (by positivity : 0 ≤ κ/2) (sq_nonneg β),mul_nonneg (sq_nonneg α) ha]

theorem vertex_two_line_quartic (P : TaylorParent 2) {x u v n m : Fin 2 → ℝ}
    (hx : ‖x‖ < (P.L : ℝ)) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hp : HasFPowerSeriesAt P.f p (realSlice x)) {κ a b α β α' β' γ : ℝ}
    (hu : VertexCriticalAxis (realChartValue P.f) x u n κ a) (hv : VertexCriticalAxis (realChartValue P.f) x v m κ b)
    (h₁ : v=α • u+β • n) (h₂ : u=α' • v+β' • m) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hκ : 0 ≤ κ) (hγ : 0 ≤ γ) (hβ : γ ≤ |β|) :
    let q := realBinaryRow (vertexFrameSeries p u v) 4
    q=twoLineQuartic a b (q.coeff 2) (4*α) (4*α') ∧ γ^2*κ/2 ≤ q.coeff 2 := by
  intro q
  let f := realChartValue P.f
  have hf := analytic_realChartValue (P.family.analytic _ (ball_subset_closedBall (mem_ball_zero_iff.mpr
    (by rwa [norm_realSlice_eq] : ‖realSlice x‖ < (P.L : ℝ)))))
  obtain ⟨h₄,h₃,hmid⟩ := hu.oblique hf h₁ ha hκ hγ hβ
  obtain ⟨h₀,h₁',_⟩ := hv.oblique hf h₂ hb hκ (le_rfl : (0 : ℝ) ≤ 0) (abs_nonneg _)
  have he (i j : ℕ) : vertexJetCoeff (vertexFrameSeries p u v) i j=vertexPlaneJet f x v u i j :=
    vertex_frame_coeff P hx hp u v i j
  have hrev (i j : ℕ) : vertexJetCoeff (vertexFrameSeries p u v) j i=vertexPlaneJet f x u v i j :=
    (he j i).trans (vertexPlaneJet_reverse hf u v i j)
  have hq₄ : q.coeff 4=a := (hrev 0 4).trans h₄
  have hq₃ : q.coeff 3=4*α*a := (hrev 1 3).trans h₃
  have hq₁ : q.coeff 1=4*α'*b := (he 1 3).trans h₁'
  have hq₀ : q.coeff 0=b := (he 0 4).trans h₀
  refine ⟨?_,hmid.trans_eq (hrev 2 2).symm⟩
  exact (vertex_quartic_from_rows (q := q) (binaryRow_degree _)).trans (by
    rw [hq₄,hq₃,hq₁,hq₀]; rfl)

theorem vertex_one_line_quartic (P : TaylorParent 2) {x u n : Fin 2 → ℝ}
    (hx : ‖x‖ < (P.L : ℝ)) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hp : HasFPowerSeriesAt P.f p (realSlice x)) {κ a : ℝ}
    (hu : VertexCriticalAxis (realChartValue P.f) x u n κ a) :
    let q := realBinaryRow (vertexFrameSeries p u n) 4
    q=shallowQuartic a (q.coeff 2) (q.coeff 1) (q.coeff 0) := by
  intro q
  have hf := analytic_realChartValue (P.family.analytic _ (ball_subset_closedBall (mem_ball_zero_iff.mpr
    (by rwa [norm_realSlice_eq] : ‖realSlice x‖ < (P.L : ℝ)))))
  have H (i j : ℕ) : vertexJetCoeff (vertexFrameSeries p u n) j i=vertexPlaneJet (realChartValue P.f) x u n i j :=
    (vertex_frame_coeff P hx hp u n j i).trans (vertexPlaneJet_reverse hf u n i j)
  have h₄ : q.coeff 4=a := (H 0 4).trans hu.depth
  have h₃ : q.coeff 3=0 := (H 1 3).trans hu.stationary
  exact (vertex_quartic_from_rows (q := q) (binaryRow_degree _)).trans (by simp [h₄,h₃,shallowQuartic])

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
