import OptimalConvergenceRates.StretchedExponentialConvergence.SphereTransfer.Geometry
import OptimalConvergenceRates.StretchedExponentialConvergence.SphereTransfer.RadialHessian
import OptimalConvergenceRates.StretchedExponentialConvergence.SphereTransfer.CosineTransfer

/-! # From the intrinsic sphere Hessian to the cube theorem's hypothesis -/

noncomputable section

open MvPolynomial

namespace OptimalConvergenceRates.StretchedExponentialConvergence.SphereTransfer

open AverageCase.Kostlan QuarticConvergence SphereBallTransfers HessianInvariant

/-- A lower bound at every spherical local minimum supplies the cosine-lift Hessian
hypothesis for the radial extension. No separate cardinality, gap, or separation is needed. -/
theorem sphereCubePolynomial_hessian {n d : ℕ} {t : ℝ} (G : Form n (2 * d))
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hunit : ∀ u ∈ sphereSet n, |G.eval u| ≤ 1)
    (hcond : SphereLocalMinHessian G t) (ht : 0 < t) (ht₁ : t ≤ 1) :
    CubeLiftLocalMinHessian (sphereCubePolynomial G) (sphereTransferCurvature d * t) := by
  apply cubeLiftLocalMinHessian_polyScale_two (spherePenalty G)
    (mul_nonneg (sphereTransferCurvature_pos d).le ht.le)
  intro x hx hmin
  refine ⟨spherePenalty_localMin_coordinates G hn hd hunit hx hmin, ?_⟩
  obtain ⟨ρ, hρ, u, hu, rfl, hρlo, hρhi, hstat⟩ :=
    spherePenalty_localMin_radial_data G hn hd hunit hx hmin
  intro v
  exact spherePenalty_hessian_lower_of_radial_stationarity G hd hcond ht ht₁
    hρ hu hρlo hρhi hstat v

end OptimalConvergenceRates.StretchedExponentialConvergence.SphereTransfer
