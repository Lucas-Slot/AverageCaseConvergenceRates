import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PositiveFifthTest
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.BinaryCoefficientControl

/-! The even Taylor test at distance one over the square root of the analytic
ratio bounds the negative part of the directional quartic in every direction. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem TaylorParent.quartic_lower_ratio {n : ℕ} (P : TaylorParent n)
    {p : FormalMultilinearSeries ℂ (Fin n → ℂ) ℂ} (hp : HasFPowerSeriesAt P.f p 0)
    {τ D E : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hD : 0 ≤ D)
    (hL : 1/Real.sqrt τ ≤ (P.L : ℝ)/2) (hK : 2*P.K/(P.L : ℝ)^2 ≤ E*τ^2)
    (v : Fin n → ℝ) (hv : ‖v‖ ≤ 1)
    (h₀ : directionalCoeff p (realSlice v) 0 ≤ D) (h₂ : directionalCoeff p (realSlice v) 2 ≤ D) :
    -(2*D+E)*τ ≤ directionalCoeff p (realSlice v) 4 := by
  let s := 1/Real.sqrt τ
  let b := directionalCoeff p (realSlice v)
  let M := 2*P.K/(P.L : ℝ)^2
  have hs : 0 < s := one_div_pos.mpr (Real.sqrt_pos.mpr hτ)
  have H := stopping_family_quintic_lower P.radius_pos P.bound_nonneg P.family hp v hv hL
  have h₁ := H s (abs_of_pos hs).le
  have h₃ := H (-s) (by rw [abs_neg,abs_of_pos hs])
  change 0 ≤ b 0+b 1*s+b 2*s^2+b 3*s^3+b 4*s^4+b 5*s^5+M*s^6 at h₁
  change 0 ≤ b 0+b 1*(-s)+b 2*(-s)^2+b 3*(-s)^3+b 4*(-s)^4+b 5*(-s)^5+M*(-s)^6 at h₃
  have he : 0 ≤ b 0+b 2*s^2+b 4*s^4+M*s^6 := by linarith only [h₁,h₃]
  have hs₂ : s^2 = 1/τ := by dsimp only [s]; rw [div_pow,one_pow,Real.sq_sqrt hτ.le]
  have hs₄ : s^4 = (1/τ)^2 := by rw [← hs₂,← pow_mul]
  have hs₆ : s^6 = (1/τ)^3 := by rw [← hs₂,← pow_mul]
  rw [hs₄,hs₆,hs₂] at he
  have H' : 0 ≤ b 0*τ^2 + b 2*τ + b 4 + M/τ := by
    convert mul_nonneg he (sq_nonneg τ) using 1 <;> field_simp <;> ring
  have hM : M/τ ≤ E*τ := (div_le_iff₀ hτ).mpr (by convert hK using 1 <;> ring)
  have hτ₂ : τ^2 ≤ τ := by simpa [sq] using mul_le_mul_of_nonneg_left hτ₁ hτ.le
  have h₀' := (mul_le_mul_of_nonneg_right h₀ (sq_nonneg τ)).trans
    (mul_le_mul_of_nonneg_left hτ₂ hD)
  have h₂' := mul_le_mul_of_nonneg_right h₂ hτ.le
  change b 0*τ^2 ≤ D*τ at h₀'
  change b 2*τ ≤ D*τ at h₂'
  change -(2*D+E)*τ ≤ b 4
  linarith only [H',hM,h₀',h₂']

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
