import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellChordNormalCauchy

/-! # The angular displacement error from a bound on the signed profile itself -/

noncomputable section
open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- An error bounded by `M` on a doubled normal disk has a holomorphic stationary
value correction bounded by `3(M/R)²` on the entire angular parameter domain. -/
theorem elliptic_chord_minimum_from_values {U : Set ℂ} (hU : IsOpen U) {R M : ℝ}
    (hR : 0 < R) (hM : 0 ≤ M) (hsmall : 4*M ≤ R^2) (E : ℂ × ℂ → ℂ)
    (hE : ∀ a ∈ U, ∀ q ∈ closedBall (0:ℂ) (2*R), AnalyticAt ℂ E (a,q))
    (hbound : ∀ a ∈ U, ∀ q ∈ closedBall (0:ℂ) (2*R), ‖E (a,q)‖ ≤ M) :
    ∃ G V : ℂ → ℂ, ∀ a ∈ U, ‖G a‖ ≤ M/R ∧ 2*G a+ellipticChordNormalDeriv E (a,G a)=0 ∧
      AnalyticAt ℂ G a ∧ V a=G a^2+E (a,G a)-E (a,0) ∧ ‖V a‖ ≤ 3*(M/R)^2 ∧
      AnalyticAt ℂ V a ∧ ∀ q ∈ closedBall (0:ℂ) R,
        2*q+ellipticChordNormalDeriv E (a,q)=0 → q=G a := by
  let B := ellipticChordNormalDeriv E
  let C := ellipticChordNormalDeriv B
  have H (a) (ha : a ∈ U) (q) (hq : q ∈ closedBall (0:ℂ) R) :=
    hE a ha q (closedBall_subset_closedBall (by linarith only [hR]) hq)
  obtain ⟨hb,hc⟩ := elliptic_chord_cauchy_pair hR hE hbound
  have hm : M/R < R := (div_lt_iff₀ hR).mpr (by nlinarith only [hsmall,sq_pos_of_pos hR])
  have ht : 2*M/R/2=M/R := by ring
  obtain ⟨G,V,Hg⟩ := elliptic_chord_stationary_value hU (by positivity : 0 ≤ 2*M/R)
    (by rwa [ht]) E B C (fun a ha q hq ↦ H a ha q (ball_subset_closedBall hq))
    (fun a ha q hq ↦ elliptic_chord_normal_analytic (H a ha q (ball_subset_closedBall hq)))
    (fun a ha q hq ↦ elliptic_chord_normal_deriv (H a ha q hq))
    (fun a ha q hq ↦ elliptic_chord_normal_deriv (elliptic_chord_normal_analytic (H a ha q hq)))
    hb (fun a ha q hq ↦ (hc a ha q hq).trans ((div_le_one (sq_pos_of_pos hR)).mpr hsmall))
  refine ⟨G,V,?_⟩
  intro a ha
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := Hg a ha
  exact ⟨h₁.trans_eq ht,h₂,h₃,h₄,h₅.trans_eq (by ring),h₆,h₇⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
