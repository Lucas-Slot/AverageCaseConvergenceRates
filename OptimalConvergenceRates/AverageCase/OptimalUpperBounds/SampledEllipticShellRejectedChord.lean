import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellAnalyticTwoLines
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellChordSubtraction

/-! # Harmonic windows forced by rejection of a real two-line subtraction -/

noncomputable section
open Set Metric Complex Filter Topology
open scoped ComplexConjugate
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- At a signed-chord minimum, the angular amplitude can exceed the
real error, holomorphic fourth-derivative error and subtraction cost only
when the original profile admits the corresponding real line-pair square. -/
theorem elliptic_rejected_chord_amplitudes {f F : ℂ → ℝ} {D : Set ℂ} {v : ℂ}
    {a t R η M ρ : ℝ} (c k : ℂ) (ht : 0 ≤ t) (hR : 0 ≤ R) (hρ : 0 < ρ)
    (hpos : ∀ z, 0 ≤ F z) (hhom : ∀ (r : ℝ) (z : ℂ), F ((r:ℂ)*z)=r^4*F z)
    (hin : ∀ z ∈ D, ‖z-v‖ ≤ R → F (z-v) ≤ ‖z-v‖^2*(f z-f v))
    (hout : ∀ z ∈ D, R ≤ ‖z-v‖ → t*‖z-v‖^4 ≤ f z-f v)
    (hreal : ∀ z, |F z-ellipticHomogeneousChordModel a c k z| ≤ η*‖z‖^4)
    (hE : ∀ u : ℂ, ‖u‖=1 → ∃ E : ℂ → ℂ,
      (∀ x ∈ Icc (-24:ℝ) 24, DiffContOnCl ℂ E (ball (x:ℂ) ρ)) ∧
      (∀ x ∈ Icc (-24:ℝ) 24, ∀ z ∈ sphere (x:ℂ) ρ, ‖E z‖ ≤ M) ∧
      ∀ x ∈ Icc (-24:ℝ) 24, ∀ᶠ y : ℝ in 𝓝 x,
        F (u*((y:ℂ)+I))=ellipticHomogeneousChordModel a c k (u*((y:ℂ)+I))+(E y).re)
    (hfail : ¬∃ n m : ℂ, ‖n‖=1 ∧ ‖m‖=1 ∧ ∀ z ∈ D,
      t*(conj n*(z-v)).re^2*(conj m*(z-v)).re^2 ≤ f z-f v) :
    max ‖c‖ ‖k‖ ≤ max (4*η) (max (24*M/ρ^4) (48*t*R^2)) := by
  by_contra! h
  have H := max_lt_iff.mp h
  obtain ⟨HC,HS⟩ := max_lt_iff.mp H.2
  have hS : 0 < max ‖c‖ ‖k‖ := (by positivity : 0 ≤ 48*t*R^2).trans_lt HS
  have Hr (z : ℂ) := (hreal z).trans (mul_le_mul_of_nonneg_right
    (by linarith only [H.1] : η ≤ max ‖c‖ ‖k‖ / 4) (pow_nonneg (norm_nonneg z) 4))
  obtain ⟨n,m,hn,hm,Hnm⟩ := elliptic_two_lines_of_analytic_error F a c k hS hpos hhom Hr hρ HC.le hE
  exact hfail ⟨n,m,hn,hm,elliptic_chord_pair_subtract ht hR hn hm (by linarith only [HS]) Hnm hin hout⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
