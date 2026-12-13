import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexFrameCoefficients

/-! The two mixed coefficients that vanish at the moving well, and the normal
quartic curvature, read in the very same frame as the local line tests. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem vertex_tilted_cubic_row {q r : Fin 4 → ℝ} {s l : ℝ}
    (h : ∀ t : ℝ, binaryCubicValue r 1 t = l^3*binaryCubicValue q (1-t*s) (s+t)) :
    r 1 = l^3*mixedCubicAtSlope q s := by
  have h₁ := h 1
  have h₂ := h (-1)
  have h₃ := h 2
  have h₄ := h (-2)
  unfold binaryCubicValue at h₁ h₂ h₃ h₄
  simp [mixedCubicAtSlope,mixedCubicTilt,mixedCubicTiltCoeff,Fin.sum_univ_succ]
  linear_combination (2/3)*h₁-(2/3)*h₂-(1/12)*h₃+(1/12)*h₄

theorem vertex_tilted_quartic_rows {q r : Fin 5 → ℝ} {s l : ℝ}
    (h : ∀ t : ℝ, binaryQuarticValue r 1 t = l^4*binaryQuarticValue q (1-t*s) (s+t)) :
    r 0=l^4*binaryQuarticValue q 1 s ∧ r 1=l^4*angularQuarticSlope q s ∧
    2*r 2-4*r 0=l^4*((1+s^2)*angularQuarticCurvature q s-4*s*angularQuarticSlope q s) := by
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h (-1)
  have h₃ := h 2
  have h₄ := h (-2)
  refine ⟨by simpa [binaryQuarticValue] using h₀,?_,?_⟩ <;>
    unfold binaryQuarticValue at h₀ h₁ h₂ h₃ h₄
  · unfold angularQuarticSlope
    linear_combination (2/3)*h₁-(2/3)*h₂-(1/12)*h₃+(1/12)*h₄
  · unfold angularQuarticCurvature angularQuarticSlope
    linear_combination (4/3)*h₁+(4/3)*h₂-(1/12)*h₃-(1/12)*h₄-(13/2)*h₀

def vertexTiltedWeak (e : Fin 2 → ℝ) (s l : ℝ) := l • (e+s • vertexNormal e)
def vertexTiltedNormal (e : Fin 2 → ℝ) (s l : ℝ) := l • (vertexNormal e-s • e)

theorem vertex_tilted_coefficients (P : TaylorParent 2) {x : Fin 2 → ℝ} (hx : ‖x‖ < (P.L : ℝ))
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt P.f p (realSlice x))
    (e : Fin 2 → ℝ) (s l : ℝ) :
    let q := vertexJets (realChartValue P.f) e (vertexNormal e) 4 x
    let b := vertexJets (realChartValue P.f) e (vertexNormal e) 3 x
    let c := vertexJetCoeff (vertexFrameSeries p (vertexTiltedNormal e s l) (vertexTiltedWeak e s l))
    c 1 2=l^3*mixedCubicAtSlope b s ∧ c 0 4=l^4*binaryQuarticValue q 1 s ∧
    c 1 3=l^4*angularQuarticSlope q s ∧
    2*c 2 2-4*c 0 4=l^4*((1+s^2)*angularQuarticCurvature q s-4*s*angularQuarticSlope q s) := by
  intro q b c
  let E := vertexTiltedWeak e s l
  let N := vertexTiltedNormal e s l
  let f := realChartValue P.f
  have hf := analytic_realChartValue (P.family.analytic _ (ball_subset_closedBall
    (mem_ball_zero_iff.mpr (by rwa [norm_realSlice_eq] : ‖realSlice x‖ < (P.L : ℝ)))))
  have hv (t : ℝ) : (1 : ℝ) • E+t • N = (l*(1-t*s)) • e+(l*(s+t)) • vertexNormal e := by
    dsimp only [E,N,vertexTiltedWeak,vertexTiltedNormal]
    module
  have H₃ : (vertexJets f E N 3 x) 1=l^3*mixedCubicAtSlope b s := by
    apply vertex_tilted_cubic_row
    intro t
    calc _ = binaryCubicValue b (l*(1-t*s)) (l*(s+t)) := by
           rw [vertex_cubic_value hf,vertex_cubic_value hf,hv]
         _ = _ := by unfold binaryCubicValue; ring
  have H₄ := @vertex_tilted_quartic_rows q (vertexJets f E N 4 x) s l (fun t ↦ by
    calc _ = binaryQuarticValue q (l*(1-t*s)) (l*(s+t)) := by
           rw [vertex_quartic_value hf,vertex_quartic_value hf,hv]
         _ = _ := by unfold binaryQuarticValue; ring)
  dsimp only [c]
  simp only [vertex_frame_coeff P hx hp]
  exact ⟨H₃,H₄.1,H₄.2.1,H₄.2.2⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
