import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexObliqueDepthRows

/-! The exact cubic and quartic rows at the critical axes, and the change
between an orthogonal well frame and the other oblique direction. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def vertexWellAxis (e : Fin 2 → ℝ) (s : ℝ) := e+s • vertexNormal e
def vertexWellNormal (e : Fin 2 → ℝ) (s : ℝ) := vertexNormal e-s • e

structure VertexCriticalAxis (f : (Fin 2 → ℝ) → ℝ) (x u n : Fin 2 → ℝ) (κ a : ℝ) : Prop where
  mixed_cubic : vertexPlaneJet f x u n 1 2=0
  depth : vertexPlaneJet f x u n 0 4=a
  stationary : vertexPlaneJet f x u n 1 3=0
  curvature : κ ≤ 2*vertexPlaneJet f x u n 2 2-4*a

theorem vertex_well_axis_norm {e : Fin 2 → ℝ} (he : e 0^2+e 1^2=1) {s : ℝ} (hs : |s| ≤ 1) :
    ‖vertexWellAxis e s‖ ≤ 2 ∧ ‖vertexWellNormal e s‖ ≤ 2 := by
  simpa only [vertexWellAxis,vertexWellNormal,vertexTiltedWeak,vertexTiltedNormal,one_smul,mul_one] using
    vertex_tilted_norm he hs zero_le_one

theorem vertex_well_critical_axis (P : TaylorParent 2) {x : Fin 2 → ℝ} (hx : ‖x‖ < (P.L : ℝ))
    (e : Fin 2 → ℝ) (s : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    let f := realChartValue P.f
    let q := vertexJets f e (vertexNormal e) 4 x
    let b := vertexJets f e (vertexNormal e) 3 x
    mixedCubicAtSlope b s=0 → angularQuarticSlope q s=0 → κ ≤ angularQuarticCurvature q s →
      VertexCriticalAxis f x (vertexWellAxis e s) (vertexWellNormal e s) κ (binaryQuarticValue q 1 s) := by
  intro f q b hmix hs hc
  obtain ⟨p,hp⟩ := P.family.analytic _ (ball_subset_closedBall (mem_ball_zero_iff.mpr
    (by rwa [norm_realSlice_eq] : ‖realSlice x‖ < (P.L : ℝ))))
  obtain ⟨h₁,h₂,h₃,h₄⟩ := vertex_tilted_coefficients P hx hp e s 1
  simp only [vertex_line_dilate P hx hp,one_pow,one_mul] at h₁ h₂ h₃ h₄
  change vertexLineCoeff f x e s 1 2=mixedCubicAtSlope b s at h₁
  change vertexLineCoeff f x e s 0 4=binaryQuarticValue q 1 s at h₂
  change vertexLineCoeff f x e s 1 3=angularQuarticSlope q s at h₃
  change 2*vertexLineCoeff f x e s 2 2-4*vertexLineCoeff f x e s 0 4=
    (1+s^2)*angularQuarticCurvature q s-4*s*angularQuarticSlope q s at h₄
  rw [h₂,hs,mul_zero,sub_zero] at h₄
  exact ⟨h₁.trans hmix,h₂,h₃.trans hs,h₄ ▸ (hc.trans (le_mul_of_one_le_left (hκ.trans hc)
    (le_add_of_nonneg_right (sq_nonneg s))))⟩

theorem vertex_well_decomposition {e v : Fin 2 → ℝ} (he : e 0^2+e 1^2=1) {s : ℝ}
    (hs : |s| ≤ 1) (hv : ‖v‖ ≤ 2) {κ : ℝ} (hκ : κ ≤ |vertexDet (vertexWellAxis e s) v|) :
    ∃ α β : ℝ, v=α • vertexWellAxis e s+β • vertexWellNormal e s ∧ |α| ≤ 8 ∧ |β| ≤ 8 ∧ κ/2 ≤ |β| := by
  let u := vertexWellAxis e s
  let n := vertexWellNormal e s
  let h := 1+s^2
  have hh : 1 ≤ h := le_add_of_nonneg_right (sq_nonneg s)
  have hh' := zero_lt_one.trans_le hh
  have hh₂ : h ≤ 2 := by
    have H := pow_le_pow_left₀ (abs_nonneg _) hs 2
    rw [sq_abs,one_pow] at H
    dsimp only [h]; linarith only [H]
  let α := vertexDot u v/h
  let β := vertexDet u v/h
  have hsquare : u 0^2+u 1^2=h := by
    change (e 0+s*(-e 1))^2+(e 1+s*e 0)^2=1+s^2
    nlinarith only [he,congrArg (fun t : ℝ ↦ t*s^2) he]
  have hn : n=vertexNormal u := by
    funext i; fin_cases i
    · change -e 1-s*e 0= -(e 1+s*e 0); ring
    · change e 0-s*e 1=e 0+s*(-e 1); ring
  obtain ⟨hu,_⟩ := vertex_well_axis_norm he hs
  have H (i j : Fin 2) : |u i*v j| ≤ 4 := by
    rw [abs_mul]
    exact (mul_le_mul ((norm_le_pi_norm u i).trans hu) ((norm_le_pi_norm v j).trans hv)
      (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hα : |α| ≤ 8 := by
    change |vertexDot u v/h| ≤ 8
    rw [abs_div,abs_of_pos hh']
    apply (div_le_self (abs_nonneg _) hh).trans
    apply (abs_add_le ..).trans
    linarith only [H 0 0,H 1 1]
  have hβ : |β| ≤ 8 := by
    change |vertexDet u v/h| ≤ 8
    rw [abs_div,abs_of_pos hh']
    apply (div_le_self (abs_nonneg _) hh).trans
    apply (abs_sub ..).trans
    linarith only [H 0 1,H 1 0]
  have hd : |β| *h=|vertexDet u v| := by dsimp only [β]; rw [abs_div,abs_of_pos hh',div_mul_cancel₀ _ hh'.ne']
  refine ⟨α,β,?_,hα,hβ,?_⟩
  · change v=α • u+β • n
    rw [hn]
    funext i
    fin_cases i
    · change v 0=(u 0*v 0+u 1*v 1)/h*u 0+(u 0*v 1-u 1*v 0)/h*(-u 1)
      field_simp [hh'.ne']
      nlinarith only [congrArg (fun y : ℝ ↦ y*v 0) hsquare]
    · change v 1=(u 0*v 0+u 1*v 1)/h*u 1+(u 0*v 1-u 1*v 0)/h*u 0
      field_simp [hh'.ne']
      nlinarith only [congrArg (fun y : ℝ ↦ y*v 1) hsquare]
  · have H' := mul_le_mul_of_nonneg_left hh₂ (abs_nonneg β)
    change κ ≤ |vertexDet u v| at hκ
    linarith only [hd,hκ,H']

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
