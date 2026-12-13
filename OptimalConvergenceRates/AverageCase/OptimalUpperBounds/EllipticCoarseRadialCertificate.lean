import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticCoarseStationaryFactor
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticBalancedHarmonicCertificate

/-! A positive radial square of radius R has an exact four-square certificate
whenever the analytic perturbation is bounded by a sufficiently small multiple of R⁵. -/

noncomputable section

open Set Metric Complex
open scoped ComplexConjugate ComplexOrder Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_coarse_radial_certificate {b D : ℝ} (hb : 16 ≤ b) (hD : 1 ≤ D) :
    ∃ κ K : ℝ, 0 < κ ∧ 0 ≤ K ∧ ∀ {R τ c₀ : ℝ}, 0 < R → R ≤ 1 → 0 < τ → τ ≤ κ*R^5 →
      ∀ {P : ℂ × ℂ → ℂ}, AnalyticOnNhd ℂ P (ball 0 (8*b)) →
      (∀ w ∈ ball (0 : ℂ × ℂ) (8*b), ‖P w‖ ≤ D*τ) →
      (∀ w ∈ ball (0 : ℂ × ℂ) (8*b), w.2=conj w.1 → 0 ≤ ellipticPhysicalProfile (R^2) c₀ P w) →
      LocalSquareFactors (ellipticPhysicalProfile (R^2) c₀ P ∘ ellipticNullCoordinates) (b/64) 0 (K+max 0 c₀) 4 := by
  have hb₀ : 0 < b := by linarith
  have hD₀ := zero_lt_one.trans_le hD
  let C := 6*b*D
  have hC : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨κ,hκ,small⟩ := elliptic_balanced_smallness hb₀.le (by positivity : 0 ≤ 3*D)
    (by norm_num : (0:ℝ) ≤ 1) hC
  refine ⟨κ,1+(2*((b/8)^2+1))^2,hκ,by positivity,?_⟩
  intro R τ c₀ hR hR₁ hτ hτR P hP hbP hpos
  let A := Real.sqrt (C*(1+(1:ℝ)^2)*τ/R)
  let M := (1+((b/2)^2+R^2)/(2*R^2))*(4*A)
  have htR : τ/R ≤ κ*R^4 := (div_le_iff₀ hR).mpr (hτR.trans_eq (by ring))
  obtain ⟨hgs₃,hs₃,hM⟩ := small hR hR₁ hτ hR hR₁ htR
  change _+2*M^2 ≤ 1/2 at hs₃
  change M ≤ 1 at hM
  have hq : D*τ/R^4 ≤ (3*D)*τ/R^4 := div_le_div_of_nonneg_right
    (by linarith only [mul_nonneg hD₀.le hτ.le]) (pow_nonneg hR.le 4)
  have hgs := hq.trans hgs₃
  obtain ⟨G,hG,hg,c,hc,hc₀,H,hH,he,hbound⟩ := elliptic_coarse_stationary_factor hb hR hR₁
    (mul_nonneg hD₀.le hτ.le) hgs hP hbP hpos
  have hA₀ : 0 ≤ A := Real.sqrt_nonneg _
  have hA (z : ℂ) (hz : ‖z‖=R/b ∨ ‖z‖=b/R) : ‖H z‖ ≤ A := by
    apply (sq_le_sq₀ (norm_nonneg _) hA₀).mp
    rw [show A^2=C*(1+(1:ℝ)^2)*τ/R from Real.sq_sqrt (by positivity)]
    exact (hbound z hz).trans_eq (by dsimp only [C]; ring)
  have hs : D*τ+3*(2*b)^2*(5*(2*b)^2+2)*(D*τ/R^4)+2*(D*τ)+2*M^2 ≤ 1/2 := by
    have hm := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 3*(2*b)^2*(5*(2*b)^2+2))
    linarith only [hs₃,hm,mul_nonneg (mul_nonneg hτ.le (pow_nonneg hR.le 4)) hR.le]
  have inc : ball (0 : ℂ × ℂ) (4*b) ⊆ ball 0 (8*b) := ball_subset_ball (by linarith)
  obtain ⟨p,q,k,Hsq⟩ := elliptic_stationary_conic_squares hb hR hR₁ hgs hc₀ hA₀
    (hP.mono inc) (fun w hw ↦ hbP w (inc hw)) (fun w hw ↦ hpos w (inc hw)) hG hg hH he hA hs hM
  exact elliptic_four_squares_of_conic_repair hb hc Hsq

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
