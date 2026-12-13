import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellChordStationaryValue

/-! # Cauchy estimates for the chord-minimum derivative equation -/

noncomputable section
open Set Metric Complex
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def ellipticChordNormalDeriv (E : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ := fderiv ℂ E z (0,1)

theorem elliptic_chord_normal_deriv {E : ℂ × ℂ → ℂ} {a q : ℂ} (h : AnalyticAt ℂ E (a,q)) :
    HasDerivAt (fun z ↦ E (a,z)) (ellipticChordNormalDeriv E (a,q)) q := by
  exact (h.differentiableAt.hasFDerivAt.comp q (hasFDerivAt_prodMk_right a q (𝕜:=ℂ))).hasDerivAt

theorem elliptic_chord_normal_analytic {E : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : AnalyticAt ℂ E z) :
    AnalyticAt ℂ (ellipticChordNormalDeriv E) z :=
  ((ContinuousLinearMap.apply ℂ ℂ ((0,1) : ℂ × ℂ)).analyticAt _).comp h.fderiv

theorem elliptic_chord_normal_cauchy {E : ℂ × ℂ → ℂ} {a q : ℂ} {r M : ℝ} (hr : 0 < r)
    (h : ∀ z ∈ closedBall q r, AnalyticAt ℂ E (a,z))
    (hM : ∀ z ∈ sphere q r, ‖E (a,z)‖ ≤ M) :
    ‖ellipticChordNormalDeriv E (a,q)‖ ≤ M/r := by
  have H (z : ℂ) (hz : z ∈ closedBall q r) := elliptic_chord_normal_deriv (h z hz)
  have hc : DiffContOnCl ℂ (fun z ↦ E (a,z)) (ball q r) := by
    constructor
    · exact fun z hz ↦ (H z (ball_subset_closedBall hz)).differentiableAt.differentiableWithinAt
    · rw [closure_ball q hr.ne']
      exact fun z hz ↦ (H z hz).continuousAt.continuousWithinAt
  have Hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 1 hr hc hM
  simpa only [iteratedDeriv_one,(H q (mem_closedBall_self hr.le)).deriv,Nat.factorial_one,
    Nat.cast_one,one_mul,pow_one] using Hc

/-- A single complex value bound on the enlarged normal disk implies both
derivative bounds for the holomorphic critical graph. -/
theorem elliptic_chord_cauchy_pair {U : Set ℂ} {E : ℂ × ℂ → ℂ} {R M : ℝ} (hR : 0 < R)
    (hE : ∀ a ∈ U, ∀ q ∈ closedBall (0:ℂ) (2*R), AnalyticAt ℂ E (a,q))
    (hM : ∀ a ∈ U, ∀ q ∈ closedBall (0:ℂ) (2*R), ‖E (a,q)‖ ≤ M) :
    (∀ a ∈ U, ∀ q ∈ closedBall (0:ℂ) R, ‖ellipticChordNormalDeriv E (a,q)‖ ≤ 2*M/R) ∧
    (∀ a ∈ U, ∀ q ∈ closedBall (0:ℂ) R,
      ‖ellipticChordNormalDeriv (ellipticChordNormalDeriv E) (a,q)‖ ≤ 4*M/R^2) := by
  have hrad : 0 < R/2 := by positivity
  have hball {A : ℝ} {a z : ℂ} (ha : a ∈ closedBall (0:ℂ) A) (hz : z ∈ closedBall a (R/2)) :
      z ∈ closedBall (0:ℂ) (A+R/2) := by
    apply mem_closedBall_zero_iff.mpr
    have H := norm_sub_norm_le z a
    have H₀ := mem_closedBall_iff_norm.mp hz
    linarith only [H,H₀,mem_closedBall_zero_iff.mp ha]
  have H₁ (a) (ha : a ∈ U) (q) (hq : q ∈ closedBall (0:ℂ) (3*R/2)) :
      ‖ellipticChordNormalDeriv E (a,q)‖ ≤ 2*M/R := by
    have hsub : closedBall q (R/2) ⊆ closedBall (0:ℂ) (2*R) := by
      intro z hz
      convert hball hq hz using 2 <;> ring
    have H := elliptic_chord_normal_cauchy hrad (fun z hz ↦ hE a ha z (hsub hz))
      (fun z hz ↦ hM a ha z (hsub (sphere_subset_closedBall hz)))
    convert H using 1 <;> ring
  refine ⟨fun a ha q hq ↦ H₁ a ha q (closedBall_subset_closedBall (by linarith only [hR]) hq),?_⟩
  intro a ha q hq
  have hsub : closedBall q (R/2) ⊆ closedBall (0:ℂ) (3*R/2) := by
    intro z hz
    convert hball hq hz using 2 <;> ring
  have H := elliptic_chord_normal_cauchy hrad (fun z hz ↦ elliptic_chord_normal_analytic
    (hE a ha z (closedBall_subset_closedBall (by linarith only [hR]) (hsub hz))))
    (fun z hz ↦ H₁ a ha z (hsub (sphere_subset_closedBall hz)))
  convert H using 1 <;> ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
