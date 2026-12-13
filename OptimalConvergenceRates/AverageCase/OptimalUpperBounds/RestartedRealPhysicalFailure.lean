import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RestartedRealRootMean
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledHorizontalLogRestart

/-! Transport of the two measured real-root alternatives to failure heights
at the physical radius. -/

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem TaylorParent.half_radius_of_small_ratio (P : TaylorParent 2) {D τ X : ℝ} (hD : 1 ≤ D)
    (hτ : 0 ≤ τ) (hX : 0 ≤ X) (hrad : 1/(P.L : ℝ)^2 ≤ D*τ^2)
    (hsmall : τ ≤ 1/(2*(X+1)*D)) : X ≤ (P.L : ℝ)/2 := by
  have hd := zero_lt_one.trans_le hD
  have hmul : D*τ ≤ 1/(2*(X+1)) := calc
    _ ≤ D*(1/(2*(X+1)*D)) := mul_le_mul_of_nonneg_left hsmall hd.le
    _ = _ := by field_simp
  have hsq : (1/(P.L : ℝ))^2 ≤ (D*τ)^2 := by
    rw [one_div_pow,mul_pow]
    exact hrad.trans (mul_le_mul_of_nonneg_right (by nlinarith only [hD,sq_nonneg (D-1)]) (sq_nonneg _))
  have hle := (sq_le_sq₀ (by positivity) (mul_nonneg hd.le hτ)).mp hsq
  have hL : 0 < (P.L : ℝ) := P.radius_pos
  have hinv := (div_le_div_iff₀ hL (by positivity : 0 < 2*(X+1))).mp (hle.trans hmul)
  linarith only [hinv]

/-- At the original radius a failed height is bounded by the truncation shift
or by the measured Gaussian majorant, with its two mesh powers restored. -/
theorem restarted_real_physical_failure {n k₀ k₁ m N : ℕ} {f : (Fin 2 → ℂ) → ℂ}
    {F : (Fin n → ℂ) → ℂ} {R R' V V' target s j amp tol H E Y Emax : ℝ} {g : ℝ≥0∞}
    (hj : 0 < j) (hamp : 0 ≤ amp) (hR : R' ≤ R) (hV : V ≤ V') (hN : k₁ ≤ N)
    (hH : H ≤ tol) (hY : Y*s^2 ≤ tol) (hE : E ≤ Emax) (hE' : Y ≤ Emax)
    (hk₀ : k₀ ≤ m) (hk₁ : 15 ≤ m)
    (lift : ∀ {v B : ℝ} {k : ℕ}, 0 ≤ v → v ≤ tol → k ≤ m → B ≤ Emax → LocalSquareFactors f 8 v B k →
      chartCertificate F R (4*amp*v) V k₁)
    (localData : chartCertificate f 8 H E k₀ ∨
      ∃ y ≥ 0, ∃ k ≤ 15, y ≤ Y*s^2 ∧ LocalSquareFactors f 8 y Y k ∧
        ENNReal.ofReal (j⁻¹^2*amp)*ENNReal.ofReal y ≤ g)
    (fail : ¬chartCertificate F R' target V' N) :
    ENNReal.ofReal target ≤ ENNReal.ofReal (4*amp*H) + ENNReal.ofReal (4*j^2)*g := by
  have below {z : ℝ} (hc : chartCertificate F R z V k₁) : target < z := by
    obtain ⟨v,k,hv,hz,hk,hf⟩ := hc
    exact lt_of_not_ge fun h ↦ fail ⟨v,k,hv,hz.trans h,hk.trans hN,hf.mono hR hV⟩
  rcases localData with ⟨v,k,hv,hv',hk,hf⟩ | ⟨v,hv,k,hk,hv',hf,hg⟩
  · have hb := below (lift hv (hv'.trans hH) (hk.trans hk₀) hE hf)
    exact (ENNReal.ofReal_le_ofReal (hb.le.trans (mul_le_mul_of_nonneg_left hv' (by positivity)))).trans
      (le_add_of_nonneg_right bot_le)
  · have hb := below (lift hv (hv'.trans hY) (hk.trans hk₁) hE' hf)
    apply (ENNReal.ofReal_le_ofReal hb.le).trans
    apply le_trans _ (le_add_of_nonneg_left bot_le)
    calc
      ENNReal.ofReal (4*amp*v) = ENNReal.ofReal (4*j^2)*(ENNReal.ofReal (j⁻¹^2*amp)*ENNReal.ofReal v) := by
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ j⁻¹^2*amp),← ENNReal.ofReal_mul (by positivity : 0 ≤ 4*j^2)]
        congr 1
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hg bot_le

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
