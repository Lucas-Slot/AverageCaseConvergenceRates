import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticBalancedSmallness
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticStationaryHarmonicFactor
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticStationaryConicSquares

/-! Exact squares in original coordinates under the balanced harmonic criterion (A1). -/

noncomputable section

open Set Metric Complex
open scoped ComplexConjugate ComplexOrder Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_balanced_conic_repair {b D B : ℝ} (hb : 16 ≤ b) (hD : 1 ≤ D) (hB : 0 ≤ B) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {R τ β c₀ : ℝ}, 0 < R → R ≤ 1 → 0 < τ → 0 < β → β ≤ B →
      R ≤ κ*β → τ*β ≤ κ → τ/β ≤ κ*R^4 → ∀ {P : ℂ × ℂ → ℂ},
      AnalyticOnNhd ℂ P (ball 0 (4*b)) → (∀ w ∈ ball (0 : ℂ × ℂ) (4*b), ‖P w‖ ≤ D*τ) →
      (∀ w ∈ ball (0 : ℂ × ℂ) (4*b), w.2=conj w.1 → 0 ≤ ellipticPhysicalProfile (R^2) c₀ P w) →
      ∀ h : Fin 4 → ℂ, ‖ellipticScaledModes R h‖ = τ*R^4*β →
      (∀ w : ℂ × ℂ, ‖w‖ ≤ 8*R → ‖P w-ellipticConicModes h w‖ ≤ D*τ*R^5) →
      ∃ c ∈ Icc 0 (max 0 c₀), ∃ p q k : ℂ × ℂ → ℂ, ∀ y ∈ ball (0 : ℂ × ℂ) (b/16),
        (AnalyticAt ℂ p y ∧ AnalyticAt ℂ q y ∧ AnalyticAt ℂ k y) ∧
        (‖p y‖ ≤ 1 ∧ ‖q y‖ ≤ 1 ∧ ‖k y‖ ≤ 2*((b/8)^2+1)) ∧
        (y.2=conj y.1 → (p y).im=0 ∧ (q y).im=0 ∧ (k y).im=0) ∧
        ellipticPhysicalProfile (R^2) c₀ P y = c+(p y)^2+(q y)^2+(k y)^2 := by
  have hb₀ : 0 < b := by linarith
  obtain ⟨κ₀,K,hκ₀,hK,hs⟩ := elliptic_stationary_harmonic_factor (by linarith : 8 ≤ b) hD hB
  obtain ⟨δ,hδ,small⟩ := elliptic_balanced_smallness hb₀.le (by linarith : 0 ≤ D) hB hK
  let κ := min κ₀ δ
  refine ⟨κ,lt_min hκ₀ hδ,?_⟩
  intro R τ β c₀ hR hR₁ hτ hβ hβB hRβ hτβ hτR P hP hbP hpos h hh herr
  let a := R^2

  let A := Real.sqrt (K*(1+B^2)*τ/β)
  let M := (1+((b/2)^2+a)/(2*a))*(4*A)
  obtain ⟨hgs,hsmall,hM⟩ := small hR hR₁ hτ hβ hβB
    (hτR.trans (mul_le_mul_of_nonneg_right (min_le_right ..) (pow_nonneg hR.le 4)))
  change _+2*M^2 ≤ 1/2 at hsmall
  change M ≤ 1 at hM
  obtain ⟨G,hG,hg,c,hc,hc₀,H,hH,he,hinner,houter⟩ := hs hR hR₁ hτ hβ hβB hgs
    (hRβ.trans (mul_le_mul_of_nonneg_right (min_le_left ..) hβ.le)) (hτβ.trans (min_le_left ..))
    hP hbP hpos h hh herr
  have hA2 : A^2=K*(1+B^2)*τ/β := Real.sq_sqrt (by positivity)
  have hA (z : ℂ) (hz : ‖z‖=R/b ∨ ‖z‖=b/R) : ‖H z‖ ≤ A := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [hA2]
    rcases hz with hz | hz
    · apply (hinner z hz).trans
      rw [le_div_iff₀ hβ]
      have hbb := pow_le_pow_left₀ hβ.le hβB 2
      nlinarith only [mul_le_mul_of_nonneg_left hbb (mul_nonneg hK hτ.le),mul_nonneg hK hτ.le]
    · apply (houter z hz).trans
      apply div_le_div_of_nonneg_right _ hβ.le
      nlinarith only [mul_nonneg (mul_nonneg hK hτ.le) (sq_nonneg B)]
  exact ⟨c,hc,elliptic_stationary_conic_squares hb hR hR₁ hgs hc₀ (Real.sqrt_nonneg _)
    hP hbP hpos hG hg hH he hA hsmall hM⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
