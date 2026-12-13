import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FlagProductCoordinates
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledFiberJets

/-! The central stationary estimates in the native coordinate order of
the sampled flag. The index cast preserves every physical derivative. -/

noncomputable section
open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem physical_fiber_jets (k : ℕ) {δ A M D : ℝ} (hδ : 0 < δ) (hA : 0 ≤ A) (hM : 0 ≤ M) (hD : 1 ≤ D) :
    ∃ R J : ℝ, 0 < R ∧ 0 < J ∧ ∀ {n : ℕ} (e : n = 2+k) {σ a : ℝ}, 0 < σ → σ ≤ R →
      ∀ {P : StoppingInput n} {x : Fin n → ℝ} {V : RealFrame n}, ‖x‖ < (P.L : ℝ) →
      (∀ i, |(a^4)⁻¹ * frameJet P x V (firstAxis i)| ≤ A*σ^3) →
      (∀ i j, i.val < 2 → |(a^4)⁻¹ * frameJet P x V (secondAxes i j)| ≤ A*σ^2) →
      (∀ i j, 2 ≤ i.val → (a^4)⁻¹ * frameJet P x V (secondAxes i j) = if i=j then 1 else 0) →
      AnalyticOnNhd ℂ (parentChart P a δ x V) (closedBall 0 (1/4 : ℝ)) →
      (∀ z ∈ closedBall 0 (1/4 : ℝ), ‖parentChart P a δ x V z‖ ≤ M) →
      ∀ (o : Fin n → ℂ) (S : (Fin 2 → ℂ) →L[ℂ] (Fin n → ℂ)) (B : (Fin k → ℂ) →L[ℂ] (Fin 2 → ℂ)),
        (∀ u, ‖o+S u‖ ≤ D*(σ+‖u‖)) → (∀ u (i : Fin n), 2 ≤ i.val → ‖(o+S u) i‖ ≤ D*(σ+‖u‖)^2) →
        ‖B‖ ≤ D →
        let f (z : (Fin 2 → ℂ) × (Fin k → ℂ)) := ((2/δ^2 : ℝ) : ℂ) *
          parentChart P a δ x V (o + S z.1 + castCoordinates e.symm (hardGraphEmbedding B z.2))
        AnalyticOnNhd ℂ f (ball 0 R) ∧ (∀ z ∈ ball 0 R, ‖f z‖ ≤ J) ∧
        ‖fiberGradient f 0‖ ≤ J*σ^2 ∧ ‖fiberHessian f 0-diagonalHessian k 2‖ ≤ J*σ ∧
        ∀ u : Fin 2 → ℂ, ‖hardGradientEval _ k ((fderiv ℂ (fderiv ℂ f) 0) (u,0))‖ ≤ J*σ*‖u‖ := by
  obtain ⟨R,J,hR,hJ,H⟩ := sampled_fiber_jets k hδ hA hM hD
  refine ⟨R,J,hR,hJ,?_⟩
  intro n e
  subst n
  exact H

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
