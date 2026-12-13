import OptimalConvergenceRates.StretchedExponentialConvergence.SphereTransfer.CosineHessian

/-!
# Transferring conditioned scaled-cube minima to the cosine lift

The classification hypothesis applies to all constrained local minima on `[-2,2]^n`.
It locates them in `[-1,1]^n` and controls their ambient Hessians. Continuous cosine
sections cover boundary preimages first; the classification then puts the minimum
in the interior, where its gradient vanishes and the Hessian chain rule applies.
-/

noncomputable section

open MvPolynomial Set

namespace OptimalConvergenceRates.StretchedExponentialConvergence.SphereTransfer

open HessianInvariant

/-- The cosine lift retains an ambient Hessian lower bound when every scaled-cube
local minimum belongs to the inner cube. The conservative factor is exactly one. -/
theorem cubeLiftLocalMinHessian_polyScale_two {n : ℕ} (P : MvPolynomial (Fin n) ℝ)
    {s : ℝ} (hs : 0 ≤ s)
    (hmin : ∀ x ∈ ScaledHypercube 2 n,
      IsLocalMinOn (fun z ↦ eval z P) (ScaledHypercube 2 n) x →
      (∀ i, |x i| ≤ 1) ∧
        ∀ v : Fin n → ℝ, s * ∑ i, (v i) ^ 2 ≤
          iteratedFDeriv ℝ 2 (fun z ↦ eval z P) x (fun _ ↦ v)) :
    CubeLiftLocalMinHessian (polyScale 2 P) s := by
  intro z hz y hy v
  have hlocal := isLocalMinOn_scaledCube_of_cosineLift P hz y hy
  obtain ⟨hinner, hH⟩ := hmin (fun i ↦ 2 * cosineMap y i)
    (scaledCosineMap_mem_cube y) hlocal
  have hstationary := scaledCube_fderiv_eq_zero_of_localMin P hinner hlocal
  rw [iteratedFDeriv_scaledCosine_at_stationary P y v hstationary]
  exact (mul_le_mul_of_nonneg_left (sum_sq_le_scaledCosineVelocity y v hinner) hs).trans
    (hH (scaledCosineVelocity y v))

end OptimalConvergenceRates.StretchedExponentialConvergence.SphereTransfer
