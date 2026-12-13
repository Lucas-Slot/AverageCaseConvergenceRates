import OptimalConvergenceRates.StretchedExponentialConvergence.SphereTransfer.Bounds
import OptimalConvergenceRates.StretchedExponentialConvergence.SphereTransfer.Certificates
import OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant.MainResults

/-!
# Numerical sphere rate from the auxiliary cube objective

The sphere index `r` is the square-root degree, so the cube theorem is applied at
full weighted degree `2*r`. All constants below depend only on dimension, half the
homogeneous degree, and the exponent parameter. They contain no form or Hessian bound.
-/

noncomputable section

open MvPolynomial

namespace OptimalConvergenceRates.StretchedExponentialConvergence.SphereTransfer

open AverageCase.Kostlan QuarticConvergence SphereBallTransfers HessianInvariant

/-- The centered Fourier budget obtained from the dimension/degree-only cube norm bound. -/
def sphereTransferFourierBudget (n d : ℕ) : ℝ :=
  let E := sphereTransferDegree d
  2 * Real.sqrt (((2 * E + 1) ^ n : ℕ) : ℝ) * sphereTransferNormBudget n d

/-- Sphere error amplitude after extracting the fixed curvature loss from `κ*t`. -/
def sphereTransferAmplitude (n d : ℕ) (ξ : ℝ) : ℝ :=
  hessianInvariantAmplitude n (sphereTransferDegree d) (sphereTransferFourierBudget n d) ξ /
    sphereTransferCurvature d ^ (11 * n + 3)

/-- Sphere decay coefficient, including the exact conversion from `2*r` cube degree. -/
def sphereTransferDecay (n d : ℕ) (ξ : ℝ) : ℝ :=
  hessianInvariantDecay n (sphereTransferDegree d) (sphereTransferFourierBudget n d) ξ *
    (2 * sphereTransferCurvature d ^ 3) ^ (1 - ξ)

theorem sphereTransferFourierBudget_pos (n d : ℕ) :
    0 < sphereTransferFourierBudget n d := by
  have hM := sphereTransferNormBudget_pos n d
  unfold sphereTransferFourierBudget
  positivity

theorem sphereTransferAmplitude_pos {n : ℕ} (d : ℕ) {ξ : ℝ}
    (hn : 1 ≤ n) (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1 / 2) :
    0 < sphereTransferAmplitude n d ξ :=
  div_pos (hessianInvariantAmplitude_pos (sphereTransferDegree d) hn
    (sphereTransferFourierBudget_pos n d) hξ₀ hξ₁)
    (pow_pos (sphereTransferCurvature_pos d) _)

theorem sphereTransferDecay_pos {n : ℕ} (d : ℕ) (ξ : ℝ) (hn : 1 ≤ n) :
    0 < sphereTransferDecay n d ξ := by
  apply mul_pos (hessianInvariantDecay_pos (sphereTransferDegree d)
    (sphereTransferFourierBudget n d) ξ hn)
  exact Real.rpow_pos_of_pos (mul_pos (by norm_num)
    (pow_pos (sphereTransferCurvature_pos d) 3)) _

theorem sphereTransfer_error_eq (n d r : ℕ) {t : ℝ} (ht : 0 ≤ t) (ξ : ℝ) :
    hessianInvariantAmplitude n (sphereTransferDegree d) (sphereTransferFourierBudget n d) ξ /
      (sphereTransferCurvature d * t) ^ (11 * n + 3) *
      Real.exp (-hessianInvariantDecay n (sphereTransferDegree d)
        (sphereTransferFourierBudget n d) ξ *
        (((2 * r : ℕ) : ℝ) * (sphereTransferCurvature d * t) ^ 3) ^ (1 - ξ)) =
    sphereTransferAmplitude n d ξ / t ^ (11 * n + 3) *
      Real.exp (-sphereTransferDecay n d ξ * ((r : ℝ) * t ^ 3) ^ (1 - ξ)) := by
  have hκ := sphereTransferCurvature_pos d
  unfold sphereTransferAmplitude sphereTransferDecay
  rw [mul_pow, div_mul_eq_div_div]
  congr 1
  congr 1
  rw [show ((2 * r : ℕ) : ℝ) * (sphereTransferCurvature d * t) ^ 3 =
      (2 * sphereTransferCurvature d ^ 3) * ((r : ℝ) * t ^ 3) by push_cast; ring,
    Real.mul_rpow (by positivity) (by positivity)]
  ring

/-- Transfer the Hessian-conditioned cube rate to the sphere hierarchy.
The geometric transfer is supplied as the Hessian hypothesis for the auxiliary cube. -/
theorem sphereTransfer_hierarchy_of_cubeHessian {n d r : ℕ} {t ξ : ℝ}
    (G : Form n (2 * d)) (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hunit : ∀ u ∈ sphereSet n, |G.eval u| ≤ 1)
    (hcond : CubeLiftLocalMinHessian (sphereCubePolynomial G) (sphereTransferCurvature d * t))
    (ht : 0 < t) (ht₁ : t ≤ 1) (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1 / 2)
    (hr : n * sphereTransferDegree d ≤ r) :
    ∃ b : ℝ, sphereSOSBound G.toMvPolynomial r = (b : WithBot ℝ) ∧
      0 ≤ spherePolyMin G.toMvPolynomial - b ∧
      spherePolyMin G.toMvPolynomial - b ≤ sphereTransferAmplitude n d ξ / t ^ (11 * n + 3) *
        Real.exp (-sphereTransferDecay n d ξ * ((r : ℝ) * t ^ 3) ^ (1 - ξ)) := by
  have hκ := sphereTransferCurvature_pos d
  have hκt : sphereTransferCurvature d * t ≤ 1 :=
    (mul_le_mul_of_nonneg_left ht₁ hκ.le).trans
      (by simpa using sphereTransferCurvature_le_one d)
  have hR : 2 * n * max 1 (sphereTransferDegree d) ≤ 2 * r := by
    have hE : 1 ≤ sphereTransferDegree d := by unfold sphereTransferDegree; omega
    rw [max_eq_right hE, Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 hr
  obtain ⟨b, hb, _, herr⟩ := hessianInvariant_hierarchy_supNorm_budget
    (sphereCubePolynomial G) hn (sphereCubePolynomial_totalDegree_le G) hcond
    (sphereTransferNormBudget_pos n d) (sphereCubePolynomial_supNorm_le G hn hd hunit)
    (mul_pos hκ ht) hκt hξ₀ hξ₁ hR
  change polyMin (sphereCubePolynomial G) - b ≤
    hessianInvariantAmplitude n (sphereTransferDegree d) (sphereTransferFourierBudget n d) ξ /
      (sphereTransferCurvature d * t) ^ (11 * n + 3) *
      Real.exp (-hessianInvariantDecay n (sphereTransferDegree d)
        (sphereTransferFourierBudget n d) ξ *
        (((2 * r : ℕ) : ℝ) * (sphereTransferCurvature d * t) ^ 3) ^ (1 - ξ)) at herr
  rw [polyMin_sphereCubePolynomial G hn hd, zero_sub, sphereTransfer_error_eq n d r ht.le ξ] at herr
  obtain ⟨h, hh⟩ := spherePenalty_eq_centered_add_relation G
  have hrel : polyScale (1 / 2) (sphereCubePolynomial G) = G.toMvPolynomial -
      C (spherePolyMin G.toMvPolynomial) + sphereRelation n * h := by
    rw [sphereCubePolynomial, polyScale_comp]
    norm_num only [mul_one_div_cancel, polyScale_one]
    exact hh
  exact sphereSOSBound_error_of_cube_bound (sphereSet_nonempty hn) hrel hb herr

end OptimalConvergenceRates.StretchedExponentialConvergence.SphereTransfer
