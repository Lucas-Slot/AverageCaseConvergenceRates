import OptimalConvergenceRates.StretchedExponentialConvergence.SphereTransfer.Basic

/-! # Scalar coercivity of the radial and tangential Hessian blocks -/

noncomputable section

namespace OptimalConvergenceRates.StretchedExponentialConvergence.SphereTransfer

/-- The radial block dominates the fixed curvature loss, while the tangential block
retains at least `(1/2)^(d-1)` of its curvature. -/
theorem radialHessian_blocks_coercive {d : ℕ} (hd : 1 ≤ d) {ρ t m W a T : ℝ}
    (hρ : 0 < ρ) (hρsq : (1 / 2 : ℝ) ≤ ρ ^ 2)
    (ht : 0 < t) (ht₁ : t ≤ 1) (hm : 0 ≤ m) (hW : 0 ≤ W) (hT : t * W ≤ T) :
    sphereTransferCurvature d * t * (W + a ^ 2) ≤
      ρ ^ (2 * d - 2) * T +
        (16 * (d : ℝ) * ρ ^ 2 + 4 * (d : ℝ) * ((d - 1 : ℕ) : ℝ) * m *
          ρ ^ (2 * d - 2)) * a ^ 2 := by
  have hκ := sphereTransferCurvature_pos d
  have hκ1 := sphereTransferCurvature_le_one d
  have hp : sphereTransferCurvature d ≤ ρ ^ (2 * d - 2) := by
    have he : 2 * d - 2 = 2 * (d - 1) := by omega
    rw [he, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) hρsq (d - 1)
  have hp0 : 0 ≤ ρ ^ (2 * d - 2) := pow_nonneg hρ.le _
  have htan : sphereTransferCurvature d * t * W ≤ ρ ^ (2 * d - 2) * T := by
    calc
      _ = sphereTransferCurvature d * (t * W) := by ring
      _ ≤ ρ ^ (2 * d - 2) * (t * W) :=
        mul_le_mul_of_nonneg_right hp (mul_nonneg ht.le hW)
      _ ≤ ρ ^ (2 * d - 2) * T := mul_le_mul_of_nonneg_left hT hp0
  have hκt : sphereTransferCurvature d * t ≤ 1 :=
    (mul_le_mul_of_nonneg_left ht₁ hκ.le).trans (by simpa using hκ1)
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hextra : 0 ≤ 4 * (d : ℝ) * ((d - 1 : ℕ) : ℝ) * m *
      ρ ^ (2 * d - 2) := by positivity
  have hrad : sphereTransferCurvature d * t ≤
      16 * (d : ℝ) * ρ ^ 2 + 4 * (d : ℝ) * ((d - 1 : ℕ) : ℝ) * m *
        ρ ^ (2 * d - 2) := by nlinarith
  have hrad' := mul_le_mul_of_nonneg_right hrad (sq_nonneg a)
  nlinarith

end OptimalConvergenceRates.StretchedExponentialConvergence.SphereTransfer
