import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellChordTaylorTail

/-! # Second divided difference of the actual Taylor error on a moving chord -/

noncomputable section
open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_fiber_slope {U : Set ℂ} {F : ℂ × ℂ → ℂ} {r M : ℝ} (hr : 0 < r)
    (hF : ∀ a ∈ U, ∀ q ∈ ball (0:ℂ) r, AnalyticAt ℂ F (a,q) ∧ ‖F (a,q)‖ ≤ M)
    {a : ℂ} (ha : a ∈ U) {q : ℂ} (hq : q ∈ ball (0:ℂ) r) :
    AnalyticAt ℂ (axisSlope F) (a,q) ∧ ‖axisSlope F (a,q)‖ ≤ 2*M/r := by
  have H := hF a ha 0 (mem_ball_self hr)
  refine ⟨analytic_axisSlope (hF a ha q hq).1 H.1,?_⟩
  apply Complex.norm_dslope_le_div_of_mapsTo_ball (fun z hz ↦
    (((hF a ha z hz).1.comp (f := fun z : ℂ ↦ (a,z)) (analyticAt_const.prod analyticAt_id)).differentiableAt.differentiableWithinAt)) _ hq
  intro z hz
  rw [mem_closedBall,dist_eq_norm]
  exact (norm_sub_le ..).trans (by
    change ‖F (a,z)‖+‖F (a,0)‖ ≤ 2*M
    linarith only [(hF a ha z hz).2,H.2])

/-- The factor remains holomorphic at tangent chords. For chord length of order
`R`, dividing the fifth-order error twice costs precisely two powers of length. -/
theorem elliptic_parent_chord_division (P : TaylorParent 2)
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt P.f p 0)
    {R r B : ℝ} (hR : 0 < R) (hL : R ≤ (P.L:ℝ)/2) (hr : 0 < r) (hB : 0 ≤ B)
    (h₅ : ∀ v : Fin 2 → ℝ, ‖v‖ ≤ 1 → |directionalCoeff p (realSlice v) 5| ≤ B)
    (W : ℂ × ℂ → Fin 2 → ℂ) {U : Set ℂ}
    (hW : ∀ a ∈ U, ∀ q ∈ ball (0:ℂ) r, AnalyticAt ℂ W (a,q) ∧ ‖W (a,q)‖ ≤ R) :
    let T := ellipticQuarticRemainder P p ∘ W
    let V := axisSlope (axisSlope T)
    (∀ a q : ℂ, T (a,q)-T (a,0)-q*axisSlope T (a,0)=q^2*V (a,q)) ∧
    ∀ a ∈ U, ∀ q ∈ ball (0:ℂ) r, AnalyticAt ℂ V (a,q) ∧
      ‖V (a,q)‖ ≤ 4*(1458*B*R^5+(2*P.K/(P.L:ℝ)^2)*R^6)/r^2 := by
  intro T V
  constructor
  · intro a q
    have H := axisSlope_mul T (a,q)
    have H' := axisSlope_mul (axisSlope T) (a,q)
    change q*axisSlope T (a,q)=T (a,q)-T (a,0) at H
    change q*V (a,q)=axisSlope T (a,q)-axisSlope T (a,0) at H'
    linear_combination -H-q*H'
  · let M := 1458*B*R^5+(2*P.K/(P.L:ℝ)^2)*R^6
    have H (a) (ha : a ∈ U) (q) (hq : q ∈ ball (0:ℂ) r) :
        AnalyticAt ℂ T (a,q) ∧ ‖T (a,q)‖ ≤ M := by
      obtain ⟨h₁,h₂⟩ := hW a ha q hq
      obtain ⟨h₃,h₄⟩ := elliptic_parent_quartic_error P hp hR hL hB h₅ h₂
      exact ⟨h₃.comp h₁,h₄⟩
    intro a ha q hq
    have HH := elliptic_fiber_slope hr (fun _ ha _ hq ↦ elliptic_fiber_slope hr H ha hq) ha hq
    exact ⟨HH.1,HH.2.trans_eq (by dsimp only [M]; ring)⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
