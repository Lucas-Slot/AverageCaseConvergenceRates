import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FrozenBlockValues
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ReductionTransport
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HardGradientGraph

/-! A planar residual, its physical normalization, and the certificate
transfer to the original stopped chart. -/

noncomputable section
open Set Metric Complex Finset
open scoped ComplexOrder
open OptimalConvergenceRates.SphereBallTransfers OptimalConvergenceRates.QuarticConvergence
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

structure SampledPlanarResidual {h d : ℕ} (F : Form ((3+h)+1) (2*d)) (p : Fin (3+h) → ℝ)
    (U : ChartFrame (3+h)) (P : StoppingInput (3+h)) (a δ : ℝ) (ha : 0 < a) (hδ : 0 < δ)
    (c B R t H J M Q V : ℝ) where
  N : (HardFlagAxis h → ℝ) ≃ₗ[ℝ] (HardFlagAxis h → ℝ)
  hard_bound : ∀ w, ‖N w‖ ≤ 4*(max 1 (Real.sqrt ((3/4 : ℝ)*c))⁻¹)*a*‖w‖
  I : (Fin (3+h) → ℂ) → (Fin (3+h) → ℂ)
  f : (Fin 2 → ℂ) × (Fin (1+h) → ℂ) → ℂ
  b : (Fin 2 → ℂ) → ℂ
  G : (Fin 2 → ℂ) → (Fin (1+h) → ℂ)
  physical_value : ∀ v w, f (realSlice v,realSlice w) =
    (((2/(δ^2*a^4)) * (affineProjectiveValue F (p + U (physicalBlockPoint ha.ne' hδ.ne' N v w)) -
      spherePolyMin F.toMvPolynomial) : ℝ) : ℂ)
  inverse : ExactFlagInverse d p ((coordinateFlagFrame (sampledBlockFrame a δ ha.ne' hδ.ne' N)).trans U) R I
  inverse_flat : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ ball 0 R, ‖I z-z‖ ≤ C*‖z‖^5
  analytic_objective : AnalyticAt ℂ f 0
  hessian_bound : ‖fiberHessian f 0-diagonalHessian (1+h) 2‖ ≤ 1
  physical_jets : AnalyticOnNhd ℂ f (ball 0 t) ∧ (∀ z ∈ ball 0 t, ‖f z‖ ≤ M) ∧
    ‖fiberGradient f 0‖ ≤ M*(P.r/a)^2 ∧
    ‖fiberHessian f 0-diagonalHessian (1+h) 2‖ ≤ min (M*(P.r/a)) (1/8) ∧
    ∀ u : Fin 2 → ℂ, ‖hardGradientEval _ (1+h) ((fderiv ℂ (fderiv ℂ f) 0) (u,0))‖ ≤ M*(P.r/a)*‖u‖
  section_value : ∀ z, b z = f ((packFlagProduct h).symm (I (packFlagProduct h (z,G z))))
  graph_bound : ∀ z ∈ ball 0 t, ‖G z‖ ≤ J*(P.r/a+‖z‖)^2
  graph_analytic : AnalyticOnNhd ℂ G (ball 0 t)
  graph_stationary : ∀ z ∈ ball 0 t, fiberGradient
    (fun u ↦ f ((packFlagProduct h).symm (I (packFlagProduct h u)))) (z,G z) = 0
  inverse_analytic : AnalyticOnNhd ℂ I (ball 0 R)
  graph_real : ∀ z : Fin 2 → ℝ, ‖z‖ < t → ∀ i, (G (realSlice z) i).im = 0
  analytic_section : AnalyticOnNhd ℂ b (ball 0 t)
  section_bound : ∀ z ∈ ball 0 t, ‖b z‖ ≤ M
  nonnegative : ∀ z : Fin 2 → ℝ, ‖z‖ < t → 0 ≤ b (realSlice z)
  minimal : ∀ x : Fin 2 → ℝ, ‖x‖ < t → ∀ w : Fin (1+h) → ℝ, ‖w‖ < H/2 →
    (b (realSlice x)).re ≤ flagPullback f I x w
  real_soft_bound : ∀ z : Fin 2 → ℝ, ‖z‖ ≤ 8*(P.r/a) → (f (realSlice z,0)).re ≤ V*(P.r/a)^4
  small_value : ∀ z : Fin 2 → ℝ, ‖z‖ ≤ P.r/a → (b (realSlice z)).re ≤ V*(P.r/a)^4
  lift_factors : ∀ {k : ℕ} {η C : ℝ}, LocalSquareFactors b (Q*(P.r/a)) η C k →
    let m := 2/(δ^2*a^4)
    LocalSquareFactors P.f (pathRadiusFraction c (3+h)*P.r) (m⁻¹*η)
      (max (2*B) (m⁻¹*max C (2*H^2))) (k+2*(1+h)^2+((3+h)-2))

theorem SampledPlanarResidual.attained {h d : ℕ} {F : Form ((3+h)+1) (2*d)} {p : Fin (3+h) → ℝ}
    {U : ChartFrame (3+h)} {P : StoppingInput (3+h)} {a δ : ℝ} {ha : 0 < a} {hδ : 0 < δ}
    {c B R t H J M Q V : ℝ} (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
    (x : Fin 2 → ℝ) (hx : ‖x‖ < t) :
    ∃ w : Fin (1+h) → ℝ, ‖w‖ ≤ J*(P.r/a+‖x‖)^2 ∧ (S.b (realSlice x)).re = flagPullback S.f S.I x w := by
  let w (i : Fin (1+h)) := (S.G (realSlice x) i).re
  have he : S.G (realSlice x) = realSlice w := funext fun i ↦ Complex.ext rfl (S.graph_real x hx i)
  have hg := S.graph_bound (realSlice x) (mem_ball_zero_iff.mpr ((norm_realSlice_le x).trans_lt hx))
  rw [he,norm_realSlice_eq,norm_realSlice_eq] at hg
  refine ⟨w,hg,?_⟩
  rw [S.section_value,he,packFlagProduct_real]
  rfl

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
