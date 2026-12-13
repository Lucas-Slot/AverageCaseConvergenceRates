import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticCircleReflection

/-! A positive trace with lower modulus δ on the unit circle has a disk
factor whose squared modulus is at least δ throughout the closed unit disk. -/

noncomputable section

open Set Metric Complex
open scoped ComplexConjugate ComplexOrder Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_circle_positive_factor {δ : ℝ} (hδ : 0 < δ)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (sphere 0 1))
    (hn : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ f z)
    (hb : ∀ z : ℂ, ‖z‖ = 1 → δ ≤ ‖f z‖) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (closedBall 0 1) ∧ (∀ z, G z ≠ 0) ∧
      (∀ z : ℂ, ‖z‖ = 1 → ‖G z‖^2 = ‖f z‖) ∧ ∀ z ∈ closedBall 0 1, δ ≤ ‖G z‖^2 := by
  have hnz (z : ℂ) (hz : ‖z‖ = 1) : f z ≠ 0 := norm_pos_iff.mp (hδ.trans_le (hb z hz))
  have hlog : AnalyticOnNhd ℂ (fun z ↦ Complex.log (f z)) (sphere 0 1) := by
    intro z hz
    have hu : ‖z‖ = 1 := by simpa [mem_sphere] using hz
    exact (hf z hz).clog (Complex.mem_slitPlane_iff_not_le_zero.mpr
      (fun h ↦ hnz z hu (le_antisymm h (hn z hu))))
  obtain ⟨G,hG,hne,hbG⟩ := elliptic_circle_log_factor f hlog hnz
  refine ⟨G,hG,hne,hbG,?_⟩
  let g (z : ℂ) := ((G z)^2)⁻¹
  have hg : AnalyticOnNhd ℂ g (closedBall 0 1) :=
    fun z hz ↦ ((hG z hz).pow 2).inv (pow_ne_zero _ (hne z))
  have hpos (z : ℂ) : 0 < ‖G z‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (hne z))
  have hbd (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : ‖g z‖ ≤ δ⁻¹ := by
    have hu : ‖z‖ = 1 := by simpa [mem_sphere] using hz
    rw [show ‖g z‖ = (‖G z‖^2)⁻¹ by simp only [g,norm_inv,norm_pow]]
    exact (inv_le_inv₀ (hpos z) hδ).mpr ((hbG z hu).symm ▸ hb z hu)
  intro z hz
  exact (inv_le_inv₀ (hpos z) hδ).mp
    (by simpa only [g,norm_inv,norm_pow] using disk_max_bound zero_lt_one hg hbd z hz)

/-- The upper boundary modulus of any disk factor also bounds its interior. -/
theorem elliptic_circle_factor_upper {f G : ℂ → ℂ} {M : ℝ}
    (hG : AnalyticOnNhd ℂ G (closedBall 0 1))
    (he : ∀ z : ℂ, ‖z‖ = 1 → ‖G z‖^2 = ‖f z‖)
    (hb : ∀ z : ℂ, ‖z‖ = 1 → ‖f z‖ ≤ M) :
    ∀ z ∈ closedBall 0 1, ‖G z‖^2 ≤ M := by
  have hg : AnalyticOnNhd ℂ (fun z ↦ (G z)^2) (closedBall 0 1) := fun z hz ↦ (hG z hz).pow 2
  have hbd (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : ‖(G z)^2‖ ≤ M := by
    have hu : ‖z‖ = 1 := by simpa [mem_sphere] using hz
    rw [norm_pow,he z hu]
    exact hb z hu
  intro z hz
  simpa only [norm_pow] using disk_max_bound zero_lt_one hg hbd z hz

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
