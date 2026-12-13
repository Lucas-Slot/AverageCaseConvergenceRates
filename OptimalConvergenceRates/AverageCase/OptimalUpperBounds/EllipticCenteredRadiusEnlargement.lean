import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticCenteredRadialBounds

/-! Rounding a radius up by at most two preserves the sharp harmonic widths.
The same rounded radius controls the low jets in the localized repair. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds
namespace EllipticRadialBin

theorem factor_le_sixteen {τ ρ U : ℝ} (hτ : 0 ≤ τ) (hρ : 0 < ρ) (hU : 0 < U)
    (hUρ : U ≤ 2*ρ) : factor τ ρ ≤ 16*factor τ U := by
  let β := factor τ ρ
  have hβ : 0 ≤ β := le_min zero_le_one (by positivity)
  have hβ₁ : β ≤ 1 := min_le_left .. 
  change β ≤ 16*min 1 (τ/U^4)
  by_cases h : 1 ≤ τ/U^4
  · rw [min_eq_left h]
    exact hβ₁.trans (by norm_num)
  · rw [min_eq_right (le_of_not_ge h)]
    have hb := (le_div_iff₀ (pow_pos hρ 4)).mp (min_le_right 1 (τ/ρ^4))
    change β*ρ^4 ≤ τ at hb
    rw [show 16*(τ/U^4)=(16*τ)/U^4 by ring,le_div_iff₀ (pow_pos hU 4)]
    nlinarith only [hb,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hU.le hUρ 4) hβ]

theorem centeredBounds_enlarge {bin : EllipticRadialBin} {C K τ ρ U a : ℝ} {l H c k : ℂ}
    (hC : 0 ≤ C) (hK : 16*C ≤ K) (hτ : 0 ≤ τ) (hρ : 0 < ρ) (hρU : ρ ≤ U) (hUρ : U ≤ 2*ρ)
    (hb : bin.centeredBounds C τ ρ a l H c k) : bin.centeredBounds K τ U a l H c k := by
  have hU := hρ.trans_le hρU
  have hCK : C ≤ K := by linarith
  have hK₀ := hC.trans hCK
  have hr (j : ℕ) : ρ^j ≤ U^j := pow_le_pow_left₀ hρ.le hρU j
  have hw (j : ℕ) : C*τ*ρ^j ≤ K*τ*U^j :=
    mul_le_mul (mul_le_mul_of_nonneg_right hCK hτ) (hr j) (pow_nonneg hρ.le _) (mul_nonneg hK₀ hτ)
  have ha : C*ρ^2 ≤ K*U^2 := mul_le_mul hCK (hr 2) (sq_nonneg _) hK₀
  cases bin with
  | small =>
    obtain ⟨H₀,H₁,H₂,H₃,H₄⟩ := hb
    exact ⟨H₀.trans ha,H₁.trans (hw 3),H₂.trans (hw 2),H₃.trans (mul_le_mul_of_nonneg_right hCK hτ),
      H₄.trans (mul_le_mul_of_nonneg_right hCK hτ)⟩
  | positive =>
    have hβ : 0 ≤ factor τ ρ := le_min zero_le_one (by positivity)
    have hβ' : 0 ≤ factor τ U := le_min zero_le_one (by positivity)
    have hfac := factor_le_sixteen hτ hρ hU hUρ
    have H (j : ℕ) : C*τ*ρ^j*factor τ ρ ≤ K*τ*U^j*factor τ U := by
      calc _ ≤ C*τ*U^j*(16*factor τ U) := mul_le_mul
              (mul_le_mul_of_nonneg_left (hr j) (mul_nonneg hC hτ)) hfac hβ (by positivity)
           _ = (16*C)*τ*U^j*factor τ U := by ring
           _ ≤ K*τ*U^j*factor τ U := by gcongr
    obtain ⟨H₀,H₁,H₂,H₃,H₄⟩ := hb
    exact ⟨H₀.trans ha,H₁.trans (H 3),H₂.trans (H 2),H₃.trans (by simpa only [pow_one] using H 1),
      H₄.trans (by simpa only [pow_zero,mul_one] using H 0)⟩

theorem centeredBounds_repair_rows {bin : EllipticRadialBin} {C τ ρ U a : ℝ} {l H c k : ℂ}
    (hC : 1 ≤ C) (hτ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hρU : ρ ≤ U)
    (hτρ : τ ≤ C*ρ^2) (hb : bin.centeredBounds C τ ρ a l H c k) :
    |a| ≤ C^2*U^2 ∧ ‖l‖ ≤ C^2*U^3 ∧ ‖H‖ ≤ C^2*U^2 ∧ ‖c‖ ≤ C^2*U := by
  have hC₀ := zero_lt_one.trans_le hC
  have hCC : C ≤ C^2 := le_self_pow₀ hC (by decide)
  have hCτ : C*τ ≤ C := mul_le_of_le_one_right hC₀.le hτ₁
  have hτC₀ := mul_nonneg hC₀.le hτ
  have hr (j : ℕ) : ρ^j ≤ U^j := pow_le_pow_left₀ hρ.le hρU j
  have hR (j : ℕ) : C*ρ^j ≤ C^2*U^j := mul_le_mul hCC (hr j) (pow_nonneg hρ.le _) (sq_nonneg C)
  have hw (j : ℕ) : C*τ*ρ^j ≤ C^2*U^j := (mul_le_mul_of_nonneg_right hCτ (pow_nonneg hρ.le _)).trans (hR j)
  cases bin with
  | small =>
    obtain ⟨H₀,H₁,H₂,H₃,_⟩ := hb
    refine ⟨H₀.trans (hR 2),H₁.trans (hw 3),H₂.trans (hw 2),H₃.trans ?_⟩
    have h₂ : ρ^2 ≤ ρ := by nlinarith only [mul_le_of_le_one_right hρ.le hρ₁]
    nlinarith only [mul_le_mul_of_nonneg_left hτρ hC₀.le,mul_le_mul_of_nonneg_left (h₂.trans hρU) (sq_nonneg C)]
  | positive =>
    have hβ : factor τ ρ ≤ 1 := min_le_left .. 
    have H (j : ℕ) : C*τ*ρ^j*factor τ ρ ≤ C^2*U^j :=
      (mul_le_of_le_one_right (mul_nonneg hτC₀ (pow_nonneg hρ.le _)) hβ).trans (hw j)
    obtain ⟨H₀,H₁,H₂,H₃,_⟩ := hb
    exact ⟨H₀.trans (hR 2),H₁.trans (H 3),H₂.trans (H 2),H₃.trans (by simpa only [pow_one] using H 1)⟩

end EllipticRadialBin
end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
