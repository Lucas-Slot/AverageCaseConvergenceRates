import
  OptimalConvergenceRates.StretchedExponentialConvergence.SphereTransfer.RadialHessianProjection
import
  OptimalConvergenceRates.StretchedExponentialConvergence.SphereTransfer.RadialHessianCoercivity
import OptimalConvergenceRates.StretchedExponentialConvergence.SphereTransfer.AmbientDerivatives

/-! # Ambient coercivity of the radial extension at its local minima -/

noncomputable section

open MvPolynomial Finset
open scoped BigOperators

namespace OptimalConvergenceRates.StretchedExponentialConvergence.SphereTransfer

open AverageCase.Kostlan AverageCase.UpperBounds QuarticConvergence SphereBallTransfers

variable {n d : ℕ}

private theorem quadratic_rank_one (c : ℝ) (u v : Fin n → ℝ) :
    (∑ i, (∑ j, c * (u i * u j) * v j) * v i) = c * (dot u v) ^ 2 := by
  have hinner (i : Fin n) : ∑ j, c * (u i * u j) * v j = c * u i * dot u v := by
    rw [dot, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [hinner]
  calc
    _ = ∑ i, c * dot u v * (u i * v i) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = c * (dot u v) ^ 2 := by rw [← Finset.mul_sum]; dsimp [dot]; ring

private theorem quadratic_identity (c : ℝ) (v : Fin n → ℝ) :
    (∑ i, (∑ j, c * (if i = j then 1 else 0) * v j) * v i) =
      c * ∑ i, v i ^ 2 := by
  classical
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem quadratic_scale (c : ℝ) (A : Fin n → Fin n → ℝ) (v : Fin n → ℝ) :
    (∑ i, (∑ j, c * A i j * v j) * v i) =
      c * ∑ i, (∑ j, A i j * v j) * v i := by
  simp only [mul_assoc, ← Finset.mul_sum]

/-- The exact ambient quadratic form before imposing radial stationarity. -/
theorem spherePenalty_hessian_radial_formula (G : Form n (2 * d)) (ρ : ℝ)
    {u : Fin n → ℝ} (hu : u ∈ sphereSet n) (v : Fin n → ℝ) :
    iteratedFDeriv ℝ 2 (fun x ↦ eval x (spherePenalty G))
      (fun i ↦ ρ * u i) (fun _ ↦ v) =
      ρ ^ (2 * d - 2) * (∑ i, (∑ j, G.ambientHessian u i j * v j) * v i) +
        (16 * (d : ℝ) * ρ ^ 2 -
          4 * (d : ℝ) * (d - 1 : ℕ) * spherePolyMin G.toMvPolynomial *
            ρ ^ (2 * d - 2)) * (dot u v) ^ 2 +
        (8 * (d : ℝ) * (ρ ^ 2 - 1) -
          2 * (d : ℝ) * spherePolyMin G.toMvPolynomial * ρ ^ (2 * d - 2)) *
            ∑ i, v i ^ 2 := by
  classical
  have hentry (i j : Fin n) :
      eval (fun k ↦ ρ * u k) (pderiv j (pderiv i (spherePenalty G))) =
        ρ ^ (2 * d - 2) * G.ambientHessian u i j +
        (16 * (d : ℝ) * ρ ^ 2 -
          4 * (d : ℝ) * (d - 1 : ℕ) * spherePolyMin G.toMvPolynomial *
            ρ ^ (2 * d - 2)) * (u i * u j) +
        (8 * (d : ℝ) * (ρ ^ 2 - 1) -
          2 * (d : ℝ) * spherePolyMin G.toMvPolynomial * ρ ^ (2 * d - 2)) *
            (if i = j then 1 else 0) := by
    rw [eval_pderiv_spherePenalty_radial G ρ hu]
    ring
  rw [iteratedFDeriv_two_eval]
  simp only [hentry, add_mul, Finset.sum_add_distrib]
  rw [quadratic_scale, quadratic_rank_one, quadratic_identity]

/-- At a stationary radius the quadratic form separates into the spherical Hessian and a
uniformly positive radial term. The mixed terms vanish by homogeneous Euler identities. -/
theorem spherePenalty_hessian_stationary_formula (G : Form n (2 * d))
    (hd : 1 ≤ d) {ρ : ℝ} {u : Fin n → ℝ}
    (hu : u ∈ sphereLocalMinimizerSet G.toMvPolynomial)
    (hstat : (G.eval u - spherePolyMin G.toMvPolynomial) * ρ ^ (2 * d - 2) =
      4 * (1 - ρ ^ 2)) (v : Fin n → ℝ) :
    iteratedFDeriv ℝ 2 (fun x ↦ eval x (spherePenalty G))
      (fun i ↦ ρ * u i) (fun _ ↦ v) =
      ρ ^ (2 * d - 2) *
        dot (G.tangentHessianApply u (tangentProject u v)) (tangentProject u v) +
      (16 * (d : ℝ) * ρ ^ 2 + 4 * (d : ℝ) * (d - 1 : ℕ) *
        (G.eval u - spherePolyMin G.toMvPolynomial) * ρ ^ (2 * d - 2)) *
          (dot u v) ^ 2 := by
  have huq : ∑ i, u i ^ 2 = 1 := by simpa [sphereSet, sphereQuadratic] using hu.1
  have hnorm := tangentProject_sqNorm (v := v) huq
  rw [spherePenalty_hessian_radial_formula G ρ hu.1,
    form_hessian_tangentProject_split G hu, form_radialDerivative_eq]
  have hd₁ : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd, Nat.cast_one]
  have hd₂ : ((2 * d - 1 : ℕ) : ℝ) = 2 * (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [hd₁, hd₂, Nat.cast_mul, Nat.cast_ofNat]
  rw [← hnorm]
  linear_combination 2 * (d : ℝ) *
    ((∑ i, (tangentProject u v i) ^ 2) + (dot u v) ^ 2) * hstat

/-- Positive curvature at all spherical local minima transfers to the ambient radial
extension, with the degree-dependent loss `(1/2)^(d-1)` and no further conditioning data. -/
theorem spherePenalty_hessian_lower_of_radial_stationarity (G : Form n (2 * d))
    (hd : 1 ≤ d) {t ρ : ℝ} (hcond : SphereLocalMinHessian G t)
    (ht : 0 < t) (ht₁ : t ≤ 1) (hρ : 0 < ρ) {u : Fin n → ℝ}
    (hu : u ∈ sphereLocalMinimizerSet G.toMvPolynomial)
    (hρsqlo : 1 / 2 ≤ ρ ^ 2) (_hρsqhi : ρ ^ 2 ≤ 1)
    (hstat : (G.eval u - spherePolyMin G.toMvPolynomial) * ρ ^ (2 * d - 2) =
      4 * (1 - ρ ^ 2)) (v : Fin n → ℝ) :
    (sphereTransferCurvature d * t) * (∑ i, v i ^ 2) ≤
      iteratedFDeriv ℝ 2 (fun x ↦ eval x (spherePenalty G))
        (fun i ↦ ρ * u i) (fun _ ↦ v) := by
  have huq : ∑ i, u i ^ 2 = 1 := by simpa [sphereSet, sphereQuadratic] using hu.1
  have horth : dot u (tangentProject u v) = 0 :=
    dot_tangentProject_eq_zero_of_euclideanNorm_eq_one u v
      (by simp [euclideanNorm, huq])
  have hm : 0 ≤ G.eval u - spherePolyMin G.toMvPolynomial :=
    sub_nonneg.mpr (spherePolyMin_le_eval G.toMvPolynomial u hu.1)
  rw [spherePenalty_hessian_stationary_formula G hd hu hstat,
    ← tangentProject_sqNorm (v := v) huq]
  exact radialHessian_blocks_coercive hd hρ hρsqlo ht ht₁ hm
    (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) (hcond u hu _ horth)

end OptimalConvergenceRates.StretchedExponentialConvergence.SphereTransfer
