import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticCentralHarmonics

/-! Selection of the constant square using nonnegativity on the real circle.
The remaining constant coefficient is comparable to the true harmonic scale. -/

noncomputable section

open Set Metric Complex
open scoped ComplexOrder Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_trace_constant_of_oscillation {e c₀ : ℝ} (hv : 0 ≤ e) {f : ℂ → ℂ}
    (hn : ∀ z : ℂ, ‖z‖=1 → 0 ≤ f z) (H : ∀ z : ℂ, ‖z‖=1 → |(f z).re-c₀| ≤ e) :
    ∃ c ∈ Icc 0 (max 0 c₀), |c₀-c| ≤ e ∧ ∀ z : ℂ, ‖z‖=1 → 0 ≤ f z-(c:ℂ) := by
  let c := max 0 (c₀-e)
  have hc : 0 ≤ c := le_max_left ..
  have h₀ : -(e) ≤ c₀ := by
    linarith only [(abs_le.mp (H 1 norm_one)).2,(Complex.nonneg_iff.mp (hn 1 norm_one)).1]
  have hcc : |c₀-c| ≤ e := by
    dsimp [c]
    by_cases h : 0 ≤ c₀-e
    · rw [max_eq_right h,abs_le]; constructor <;> linarith
    · rw [max_eq_left (le_of_not_ge h),sub_zero,abs_le]; exact ⟨h₀,by linarith⟩
  refine ⟨c,⟨hc,max_le (le_max_left ..) ((by linarith only [hv] : c₀-e ≤ c₀).trans (le_max_right ..))⟩,hcc,?_⟩
  intro z hz
  obtain ⟨hr,hi⟩ := Complex.nonneg_iff.mp (hn z hz)
  have hlow : c ≤ (f z).re := max_le hr (by linarith only [(abs_le.mp (H z hz)).1])
  exact Complex.nonneg_iff.mpr ⟨by simpa only [Complex.sub_re,Complex.ofReal_re] using sub_nonneg.mpr hlow,
    by simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hi⟩

theorem elliptic_trace_constant {v c₀ : ℝ} (hv : 0 < v) {h : Fin 4 → ℂ} (hh : ‖h‖ ≤ 1) {f : ℂ → ℂ}
    (hn : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ f z)
    (herr : ∀ z : ℂ, ‖z‖ = 1 → ‖f z - ((c₀ : ℂ)+(v : ℂ)*ellipticCentralHarmonics h z)‖ ≤ v) :
    ∃ c ∈ Icc 0 (max 0 c₀), |c₀-c| ≤ 9*v ∧ ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ f z-(c : ℂ) := by
  have H (z : ℂ) (hz : ‖z‖ = 1) : |(f z).re - c₀| ≤ 9*v := by
    have h₁ := (ellipticCentralHarmonics_circle_norm h hz).trans (mul_le_mul_of_nonneg_left hh (by norm_num))
    have h₂ := norm_add_le (f z-((c₀ : ℂ)+(v : ℂ)*ellipticCentralHarmonics h z)) ((v : ℂ)*ellipticCentralHarmonics h z)
    rw [show f z-((c₀ : ℂ)+(v : ℂ)*ellipticCentralHarmonics h z)+(v : ℂ)*ellipticCentralHarmonics h z = f z-c₀ by ring,
      norm_mul,Complex.norm_real,Real.norm_of_nonneg hv.le] at h₂
    have h₃ := Complex.abs_re_le_norm (f z-c₀)
    rw [Complex.sub_re,Complex.ofReal_re] at h₃
    linarith only [h₂,h₃,herr z hz,mul_le_mul_of_nonneg_left h₁ hv.le]
  exact elliptic_trace_constant_of_oscillation (by positivity) hn H

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
