import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalShellGrid

/-! A square mesh for the two true center coordinates of a nearly radial quartic. -/

noncomputable section

open Set Metric Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def ellipticCenterGrid (P Δ : ℝ) : Finset (ℝ × ℝ) :=
  let axis := (horizontalShellGrid P Δ).filter fun g ↦ |g| ≤ P
  axis ×ˢ axis

theorem ellipticCenterGrid_norm {P Δ : ℝ} (hP : 0 ≤ P) {g : ℝ × ℝ}
    (hg : g ∈ ellipticCenterGrid P Δ) : ‖(![g.1,g.2] : Fin 2 → ℝ)‖ ≤ P := by
  obtain ⟨hg₁,hg₂⟩ := mem_product.mp hg
  apply (pi_norm_le_iff_of_nonneg hP).mpr
  intro i
  fin_cases i
  · exact (mem_filter.mp hg₁).2
  · exact (mem_filter.mp hg₂).2

theorem ellipticCenterGrid_covers {P Δ : ℝ} (hΔ : 0 < Δ) {z : Fin 2 → ℝ} (hz : ‖z‖ ≤ P) :
    ∃ g ∈ ellipticCenterGrid P Δ, ‖z - ![g.1,g.2]‖ ≤ Δ := by
  obtain ⟨a,ha,haP,hza⟩ := horizontalShellGrid_covers hΔ ((norm_le_pi_norm z 0).trans hz)
  obtain ⟨b,hb,hbP,hzb⟩ := horizontalShellGrid_covers hΔ ((norm_le_pi_norm z 1).trans hz)
  refine ⟨(a,b),mem_product.mpr ⟨mem_filter.mpr ⟨ha,haP⟩,mem_filter.mpr ⟨hb,hbP⟩⟩,?_⟩
  apply (pi_norm_le_iff_of_nonneg hΔ.le).mpr
  intro i
  fin_cases i
  · exact hza
  · exact hzb

theorem ellipticCenterGrid_card {P Δ : ℝ} (hP : 0 ≤ P) (hΔ : 0 < Δ) (hΔ₁ : Δ ≤ 1) :
    ((ellipticCenterGrid P Δ).card : ℝ) * Δ^2 ≤ (2*P+1)^2 := by
  let axis := (horizontalShellGrid P Δ).filter fun g ↦ |g| ≤ P
  have hc : (axis.card : ℝ) * Δ ≤ 2*P+1 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le ..) hΔ.le).trans
      ((horizontalShellGrid_card hP hΔ).trans (by linarith))
  change (((axis ×ˢ axis).card : ℕ) : ℝ) * Δ^2 ≤ _
  rw [card_product,Nat.cast_mul,← sq,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hc 2

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
