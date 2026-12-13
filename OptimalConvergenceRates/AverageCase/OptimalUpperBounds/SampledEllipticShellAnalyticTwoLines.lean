import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellTwoLines
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellChordPolynomial
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellChordCauchy

/-! # The uniform two-line bound from holomorphic chord errors -/

noncomputable section
open Set Metric Complex Polynomial Filter Topology
open scoped ComplexConjugate
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- A relative value bound on the real circle and a holomorphic value error
on each fixed-width affine-chart tube suffice for the projective two-line test. -/
theorem elliptic_two_lines_of_analytic_error (F : ℂ → ℝ) (a : ℝ) (c k : ℂ)
    (hS : 0 < max ‖c‖ ‖k‖) (hpos : ∀ z, 0 ≤ F z)
    (hhom : ∀ (r : ℝ) (z : ℂ), F ((r:ℂ)*z)=r^4*F z)
    (h₀ : ∀ z, |F z-ellipticHomogeneousChordModel a c k z| ≤ max ‖c‖ ‖k‖/4*‖z‖^4)
    {ρ M : ℝ} (hρ : 0 < ρ) (ht : 24*M/ρ^4 ≤ max ‖c‖ ‖k‖)
    (h : ∀ u : ℂ, ‖u‖=1 → ∃ E : ℂ → ℂ,
      (∀ x ∈ Icc (-24:ℝ) 24, DiffContOnCl ℂ E (ball (x:ℂ) ρ)) ∧
      (∀ x ∈ Icc (-24:ℝ) 24, ∀ z ∈ sphere (x:ℂ) ρ, ‖E z‖ ≤ M) ∧
      ∀ x ∈ Icc (-24:ℝ) 24, ∀ᶠ y : ℝ in 𝓝 x,
        F (u*((y:ℂ)+I))=ellipticHomogeneousChordModel a c k (u*((y:ℂ)+I))+(E y).re) :
    ∃ n m : ℂ, ‖n‖=1 ∧ ‖m‖=1 ∧ ∀ z : ℂ,
      (max ‖c‖ ‖k‖)/48*(conj n*z).re^2*(conj m*z).re^2 ≤ F z := by
  apply elliptic_projective_two_lines F a c k hS hpos hhom h₀
  intro u hu
  obtain ⟨E,hE,hM,he⟩ := h u hu
  obtain ⟨g₁,g₂,g₃,g₄,h₁,h₂,h₃,h₄,H⟩ := elliptic_holomorphic_chord_jets
    (f:=fun y : ℝ ↦ F (u*((y:ℂ)+I))) (ellipticChartModelPolynomial a c k u) E hρ hE hM
    (fun x hx ↦ by
      filter_upwards [he x hx] with y hy
      simpa only [elliptic_chart_model_eval a c k u hu] using hy)
  refine ⟨g₁,g₂,g₃,g₄,h₁,h₂,h₃,h₄,?_⟩
  intro x hx
  have Hx := (abs_le.mp (H x hx)).1
  rw [elliptic_chart_model_fourth,eval_C] at Hx
  linarith

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
