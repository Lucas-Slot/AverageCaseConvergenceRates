import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellParentChord

/-! # The linear Taylor remainder at the minimizing point of an elliptic chord -/

noncomputable section
open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_parent_gradient_remainder (P : TaylorParent 2)
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt P.f p 0) (v w : ℂ)
    {R τ D : ℝ} (hR : 0<R) (hR₁ : R≤1) (hτ : 0≤τ) (hτ₁ : τ≤1) (hD : 0≤D)
    (hv : ‖v‖≤R) (hw : ‖w‖=1) (hL : 2*R≤(P.L:ℝ)/2) (hK : 2*P.K/(P.L:ℝ)^2≤D*τ^2)
    (h₅ : ∀ x : Fin 2 → ℝ, ‖x‖≤1 → |directionalCoeff p (realSlice x) 5| ≤ D*τ) :
    ‖axisSlope (ellipticQuarticRemainder P p ∘ ellipticLaurentPlane v) (w,0)‖≤93440*D*τ*R^4 := by
  let M := 1458*(D*τ)*(2*R)^5+(2*P.K/(P.L:ℝ)^2)*(2*R)^6
  have hn : w≠0 := norm_ne_zero_iff.mp (hw.trans_ne one_ne_zero)
  have hi : ‖w⁻¹‖ = 1 := by rw [norm_inv,hw,inv_one]
  have H (a : ℂ) (ha : a ∈ ({w} : Set ℂ)) (q : ℂ) (hq : q∈ball (0:ℂ) R) :
      AnalyticAt ℂ (ellipticQuarticRemainder P p ∘ ellipticLaurentPlane v) (a,q) ∧
      ‖(ellipticQuarticRemainder P p ∘ ellipticLaurentPlane v) (a,q)‖≤M := by
    have he : a = w := ha
    subst a
    have hz := elliptic_laurent_plane_bound v w q hw.le hi.le
    have hh : ‖ellipticLaurentPlane v (w,q)‖≤2*R := by linarith only [hz,hv,(mem_ball_zero_iff.mp hq).le]
    have HH := elliptic_parent_quartic_error P hp (by positivity : 0<2*R) hL (mul_nonneg hD hτ) h₅ hh
    exact ⟨HH.1.comp (elliptic_laurent_plane_analytic v hn),HH.2⟩
  apply (elliptic_fiber_slope hR H (mem_singleton w) (mem_ball_self hR)).2.trans
  apply (div_le_iff₀ hR).mpr
  have hτ' := mul_le_mul_of_nonneg_left hτ₁ hτ
  have hr' := mul_le_mul_of_nonneg_right hR₁ (pow_nonneg hR.le 5)
  have hk := mul_le_mul_of_nonneg_right hK (pow_nonneg (by positivity : 0≤2*R) 6)
  have h₁ : (D*τ^2)*R^6≤(D*τ)*R^5 := by
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by nlinarith only [hτ'] : τ^2 ≤ τ) hD)
      (by nlinarith only [hr'] : R^6 ≤ R^5) (pow_nonneg hR.le _) (mul_nonneg hD hτ)
  dsimp only [M]
  nlinarith only [hk,h₁]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
