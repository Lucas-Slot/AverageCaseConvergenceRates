import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ObservedSelectedHeightMean
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealWindowShellScale

/-! # The real-well shell budget at the randomly selected vertex

The thickening is allowed to depend on the sample. Integration cancels its area
and retains the physical height and the two grid counts in the shell estimate. -/

noncomputable section

open Set Metric MeasureTheory Filter
open scoped ENNReal
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem selected_real_window_shell {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    {h d : ℕ} (hd : 4 ≤ 2 * d) (two : Bool) (denom : MvPolynomial (Fin (3 + h)) ℝ) (e R : ℝ)
    {r l α j L C δ F Kf B₀ H η χ θ D B P K s T ξ : ℝ}
    (hr : 0 < r) (hl : 0 < l) (hα : 0 < α) (hj : 0 < j) (hL : 0 < L)
    (hC : 0 ≤ C) (hδ : 0 < δ) (hF : 0 ≤ F) (hKf : 0 ≤ Kf)
    (hB₀ : 0 ≤ B₀) (hH : 0 < H) (hη : 0 < η) (hχ : 0 < χ)
    (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hP : 0 ≤ P) (hK : 0 ≤ K) (hs : 0 < s) (hT : 0 < T) (hξ : 0 ≤ ξ)
    {E : Set Ω} (hE : MeasurableSet E) {S : Set (Fin 2 → ℝ)} (hS : MeasurableSet S)
    (obs : Ω × (Fin 2 → ℝ) → SignedJointOutput h hd) (ho : Measurable obs)
    (hden : ∀ y ∈ S, ∀ w : SignedJointOutput h hd → ℝ≥0∞, Measurable w →
      (∫⁻ ω in E, w (obs (ω, y)) ∂μ) ≤ signedJointDensity C δ r j (α ^ 2) L * ∫⁻ v, w v)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (b : Ω → ℝ≥0∞) :
    let τ := T * L * r / (l * α * j ^ 3)
    let Δ := χ * (r / (l * j))
    let v := min (1 / 2) (η / (16 * (D + 1)))
    let Y := retainedFlagWindow h hd r l F Kf
    let amp := δ ^ 2 / 2 * (α ^ 2 * r ^ 4 * L ^ 4)
    τ ≤ 1 → B * τ ^ 2 ≤ η / 4 → θ ≤ H / v ^ 5 * Δ →
    (∀ ω, b ω ≠ 0 → ω ∈ E ∧ ∀ᶠ n in atTop, ∃ x : Fin 2 → ℝ, ∀ y ∈ closedBall x (ε n),
      y ∈ S ∧ b ω ≤ ENNReal.ofReal (j⁻¹ ^ 2 * amp) *
        mixedRealWellHeight hd two denom j e H l B₀ Δ η D B P K R τ (ξ * ε n) s Y
          (signedMixedOutput h hd L (y, obs (ω, y)))) →
    ∃ b' : Ω → ℝ≥0∞, Measurable b' ∧ (∀ ω, b ω ≤ b' ω) ∧
      (∫⁻ ω, b' ω ∂μ) ≤ ENNReal.ofReal ((ξ / 2) ^ 2) *
        ENNReal.ofReal (realWindowCostCoefficient (h := h) hd two C δ F Kf B₀ H η χ θ D B P K s τ *
          ((r ^ (6 + 4 * h) * l ^ h / l ^ 3) * r ^ 32 * α ^ 17 * j ^ 11 * (L / j) ^ 33 * T ^ 13)) := by
  intro τ Δ v Y amp hτ hsh hmix hvertex
  let J := signedJointDensity C δ r j (α ^ 2) L
  let c := ENNReal.ofReal (j⁻¹ ^ 2 * amp)
  let W (n : ℕ) := mixedRealWellHeight hd two denom j e H l B₀ Δ η D B P K R τ (ξ * ε n) s Y
  let g (n : ℕ) := W n ∘ signedMixedOutput h hd L
  have hg (n : ℕ) : Measurable (g n) :=
    (mixedRealWellHeight_measurable hd two denom j e H l B₀ Δ η D B P K R τ (ξ * ε n) s
      (show MeasurableSet Y from measurableSet_Icc)).comp (signed_mixed_output_map h d hd hL).1
  apply observed_selected_height_mean μ volume hE hS obs ho (J := J)
    (signed_joint_density_finite C δ r j (α ^ 2) L)
    hden b (fun n z ↦ c * g n z) (fun n ↦ (hg n).const_mul _) ε hε _ hvertex
  intro n
  have hh := signed_real_window_shell hd two denom e R hr hl hα hj hL hC hδ hF hKf hB₀ hH
    hη hχ hθ hθ₁ hD hB hP hK hs hT (mul_nonneg hξ (hε n).le) hτ hsh hmix
  rw [lintegral_const_mul _ (hg n), mul_left_comm J c, ←mul_assoc]
  apply hh.trans_eq
  have he : ENNReal.ofReal ((ξ * ε n) ^ 2) = ENNReal.ofReal ((2 * ε n) ^ 2) *
      ENNReal.ofReal ((ξ / 2) ^ 2) := by
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    ring
  rw [he, mul_assoc]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
