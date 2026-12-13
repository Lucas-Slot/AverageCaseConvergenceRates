import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellParentProjective
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellLaurentWindows

/-! # The angular windows forced by rejection on an actual Taylor parent -/

noncomputable section
open Set Metric Complex Finset
open scoped ComplexConjugate
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_parent_angular_and_radial_windows (P : TaylorParent 2)
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt P.f p 0)
    (d a : ℝ) (l H c T k v : ℂ) {R τ D L : ℝ} (Ω : Set ℂ) (hR : 0<R) (hR₁ : R≤1)
    (hτ : 0≤τ) (hτR : τ≤R^2) (hD : 0≤D) (hsmall : ellipticChordErrorConstant D^2*τ≤1)
    (hL₀ : 0≤L) (hv : ‖v‖≤R) (hc : ‖c‖≤D*τ) (hT : ‖T‖≤D*τ) (hk : ‖k‖≤D*τ)
    (hL : ‖v‖+64*(200*R)≤(P.L:ℝ)/2) (hK : 2*P.K/(P.L:ℝ)^2≤D*τ^2)
    (h₅ : ∀ x : Fin 2 → ℝ, ‖x‖≤1 → |directionalCoeff p (realSlice x) 5| ≤ D*τ)
    (hjet : ∀ z : ℂ, (∑ j ∈ range 5, p j (fun _ ↦ realSlice (ellipticPlanePoint z))).re =
      d+ellipticCenteredPolynomial a l H c T k z)
    (hmin : ∀ z : ℂ, ‖z-v‖≤4*R → ellipticParentValue P v≤ellipticParentValue P z)
    (hout : ∀ z ∈ Ω, 4*R≤‖z-v‖ → L*τ*‖z-v‖^4≤ellipticParentValue P z-ellipticParentValue P v)
    (hfail : ¬∃ n m : ℂ, ‖n‖=1 ∧ ‖m‖=1 ∧ ∀ z ∈ Ω,
      L*τ*(conj n*(z-v)).re^2*(conj m*(z-v)).re^2≤ellipticParentValue P z-ellipticParentValue P v) :
    let C := ellipticChordErrorConstant D
    let B := max (3010560000*(C+3*C^2)) (768*L)
    (‖c‖*‖v‖≤B*τ*R^2 ∧ ‖H‖≤3*(B*τ*R^2)) ∧
      |2*(Complex.normSq v-a)+(T*v).re|≤(2*B+(C+3*C^2)+16*L)*τ*R^2 := by
  intro C B
  obtain ⟨F,V,hpos,hhom,hV,he,hin⟩ := elliptic_parent_projective_minimum P hp d a l H c T k v
    hR hR₁ hτ hτR hD hsmall hv hc hT hk hL hK h₅ hjet hmin
  have hC : 0≤C := by dsimp [C,ellipticChordErrorConstant,ellipticTailConstant]; positivity
  have hM : 0≤(C+3*C^2)*τ*R^2 := by positivity
  obtain ⟨⟨h₁,h₂⟩,hs⟩ := elliptic_rejected_laurent_coefficients (mul_nonneg hL₀ hτ) (by positivity : 0≤4*R)
    hM V hpos hhom (fun z _ hz ↦ hin z hz) hout (fun w h₁ h₂ h₃ ↦ hV w ⟨h₁,h₂,h₃⟩) he hfail
  have HH : max (3010560000*((C+3*C^2)*τ*R^2)) (48*(L*τ)*(4*R)^2)≤B*τ*R^2 := by
    have H₁ := mul_le_mul_of_nonneg_right (le_max_left (3010560000*(C+3*C^2)) (768*L))
      (mul_nonneg hτ (sq_nonneg R))
    have H₂ := mul_le_mul_of_nonneg_right (le_max_right (3010560000*(C+3*C^2)) (768*L))
      (mul_nonneg hτ (sq_nonneg R))
    dsimp only [B]
    exact max_le (by linarith only [H₁]) (by linarith only [H₂])
  refine ⟨⟨h₁.trans HH,h₂.trans (mul_le_mul_of_nonneg_left HH (by norm_num))⟩,?_⟩
  change |2*(Complex.normSq v-a)+(T*v).re|≤2*_+_+_ at hs
  nlinarith only [hs,HH]

theorem elliptic_parent_angular_windows (P : TaylorParent 2)
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt P.f p 0)
    (d a : ℝ) (l H c T k v : ℂ) {R τ D L : ℝ} (Ω : Set ℂ) (hR : 0<R) (hR₁ : R≤1)
    (hτ : 0≤τ) (hτR : τ≤R^2) (hD : 0≤D) (hsmall : ellipticChordErrorConstant D^2*τ≤1)
    (hL₀ : 0≤L) (hv : ‖v‖≤R) (hc : ‖c‖≤D*τ) (hT : ‖T‖≤D*τ) (hk : ‖k‖≤D*τ)
    (hL : ‖v‖+64*(200*R)≤(P.L:ℝ)/2) (hK : 2*P.K/(P.L:ℝ)^2≤D*τ^2)
    (h₅ : ∀ x : Fin 2 → ℝ, ‖x‖≤1 → |directionalCoeff p (realSlice x) 5| ≤ D*τ)
    (hjet : ∀ z : ℂ, (∑ j ∈ range 5, p j (fun _ ↦ realSlice (ellipticPlanePoint z))).re =
      d+ellipticCenteredPolynomial a l H c T k z)
    (hmin : ∀ z : ℂ, ‖z-v‖≤4*R → ellipticParentValue P v≤ellipticParentValue P z)
    (hout : ∀ z ∈ Ω, 4*R≤‖z-v‖ → L*τ*‖z-v‖^4≤ellipticParentValue P z-ellipticParentValue P v)
    (hfail : ¬∃ n m : ℂ, ‖n‖=1 ∧ ‖m‖=1 ∧ ∀ z ∈ Ω,
      L*τ*(conj n*(z-v)).re^2*(conj m*(z-v)).re^2≤ellipticParentValue P z-ellipticParentValue P v) :
    let C := ellipticChordErrorConstant D
    let B := max (3010560000*(C+3*C^2)) (768*L)
    ‖c‖*‖v‖≤B*τ*R^2 ∧ ‖H‖≤3*(B*τ*R^2) :=
  (elliptic_parent_angular_and_radial_windows P hp d a l H c T k v Ω hR hR₁ hτ hτR hD hsmall
    hL₀ hv hc hT hk hL hK h₅ hjet hmin hout hfail).1

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
