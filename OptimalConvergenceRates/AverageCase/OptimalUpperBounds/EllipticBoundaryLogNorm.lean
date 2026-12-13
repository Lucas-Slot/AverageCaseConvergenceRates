import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticCircleOuterFactor
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticCircleReflection

/-! Holomorphic disk data with boundary real part equal to the logarithm of
a zero-free boundary modulus. The original boundary function may wind. -/

noncomputable section

open Set Metric Complex
open scoped ComplexConjugate Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_scaled_circle_reflect (F : ℂ → ℂ) (t : ℝ) {z : ℂ} (hz : ‖z‖=1) :
    ellipticCircleReflect F ((t:ℂ)*z) = conj (F ((t⁻¹:ℝ)*z)) := by
  simp [ellipticCircleReflect,diskReflect,Complex.inv_eq_conj hz,mul_comm]

theorem elliptic_boundary_log_norm {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F (sphere 0 1))
    (hne : ∀ z : ℂ, ‖z‖=1 → F z ≠ 0) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (closedBall 0 1) ∧
      ∀ z : ℂ, ‖z‖=1 → (G z).re = Real.log ‖F z‖ := by
  let v (z : ℂ) := F z*ellipticCircleReflect F z
  have he (z : ℂ) (hz : ‖z‖=1) : v z=((‖F z‖^2:ℝ):ℂ) := by
    change F z*ellipticCircleReflect F z=_
    rw [ellipticCircleReflect_boundary _ hz,Complex.mul_conj',Complex.ofReal_pow]
  have hv : AnalyticOnNhd ℂ (fun z ↦ Complex.log (v z)) (sphere 0 1) := by
    intro z hz
    have hu : ‖z‖=1 := by simpa [mem_sphere] using hz
    have hi : (conj z)⁻¹ ∈ sphere (0:ℂ) 1 := by simp [mem_sphere,norm_inv,hu]
    have h := (hF z hz).mul (ellipticCircleReflect_analyticAt (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)) (hF _ hi))
    have hreal : 0 < (v z).re := by rw [he _ hu,Complex.ofReal_re]; exact sq_pos_of_pos (norm_pos_iff.mpr (hne z hu))
    exact h.clog (Or.inl hreal)
  obtain ⟨L,hL,hre⟩ := elliptic_circle_real_extension _ hv
  refine ⟨fun z ↦ L z/2,fun z hz ↦ (hL z hz).div_const,?_⟩
  intro z hz
  change (L z/2).re=_
  rw [Complex.div_ofNat_re,hre z hz,Complex.log_re,he z hz,Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _),Real.log_pow]
  norm_num

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
