import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ProtectedODE
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! A smooth finite-dimensional parameter field with bounded speed stays
inside its defining compact ball for a full unit of time. -/

noncomputable section
open Set Metric
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem finite_parameter_unit_flow {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] [CompleteSpace H] (F : ℝ × H → H) (x₀ : H) (A L : NNReal) (hL : L ≤ A)
    (hD : ContDiffOn ℝ 1 F (Icc (0 : ℝ) 1 ×ˢ closedBall x₀ (A : ℝ)))
    (hB : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ closedBall x₀ (A : ℝ), ‖F (u,x)‖ ≤ L) :
    ∃ γ : ℝ → H, γ 0 = x₀ ∧ ∀ u ∈ Icc (0 : ℝ) 1, γ u ∈ closedBall x₀ (A : ℝ) ∧
      HasDerivWithinAt γ (F (u,γ u)) (Icc 0 1) u ∧ ‖γ u-x₀‖ ≤ L*u := by
  let S := Icc (0 : ℝ) 1 ×ˢ closedBall x₀ (A : ℝ)
  obtain ⟨k,hk⟩ := hD.exists_lipschitzOnWith (by decide)
    ((convex_Icc (0 : ℝ) 1).prod (convex_closedBall x₀ (A : ℝ)))
    ((isCompact_Icc (α := ℝ)).prod (isCompact_closedBall x₀ (A : ℝ)))
  apply protected_unit_flow (E := H) (fun u x ↦ F (u,x)) x₀ (a := A) (L := L) (K := k) hL _ _ hB
  · intro u hu
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa only [dist_prod_same_left] using hk.dist_le_mul (u,x) (show (u,x) ∈ S from ⟨hu,hx⟩)
      (u,y) (show (u,y) ∈ S from ⟨hu,hy⟩)
  · intro x hx
    have hmap : Continuous (fun u : ℝ ↦ (u,x)) := continuous_id.prodMk continuous_const
    exact hD.continuousOn.comp hmap.continuousOn (fun u hu ↦ ⟨hu,hx⟩)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
