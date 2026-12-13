import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalCenteredRectangle

/-! A constant shift of the restarted monic quartic scales by the fourth
power of the restart length when its certificates extend across the rectangle. -/

noncomputable section

open Set Metric
open scoped ComplexConjugate

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalSquareExtension


private theorem scale_add_constant (a : Fin 4 → ℂ) (c σ η : ℝ) (hσ : 0 < σ) :
    scaledCoefficients c σ (a + Pi.single 0 ((σ : ℂ)^4 * (η : ℂ))) =
      scaledCoefficients c σ a + Pi.single 0 (η : ℂ) := by
  have hn : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
  ext i
  fin_cases i <;> simp [scaledCoefficients, horizontalMonicValue_addConstant, Pi.single_apply]
  field_simp

/-- Bounded local factors on the restarted disk at height `η` give factors
at height `σ^4 * η` throughout a thin rectangle in the original coordinates. -/
theorem shifted_centered_rectangle_controlled (m : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧ ε=(1/horizontalExtensionCost m (10*(B+1)))/8 ∧
      K=(3*horizontalExtensionCost m (10*(B+1)))^2 ∧ ∀ (p : ℂ → Fin 4 → ℂ) {c σ η : ℝ} (ρ : DiskCompression),
      |c| ≤ 1/2 → 0 < σ → σ ≤ 1 → (ρ : ℝ) ≤ ε → ‖scaledCoefficients c σ (p 0)‖ ≤ ε →
      0 ≤ η → η ≤ ε → AnalyticOnNhd ℂ p (ball 0 1) →
      (∀ y : ℂ, ‖y‖ ≤ 1 → ∀ i, conj (p (conj y) i) = p y i) → ∀ {k : ℕ}, k ≤ m →
      LocalSquareFactors (normalizedResidual (fun z : Fin 2 → ℂ ↦
        horizontalTranslatedMonic p c (z 0, z 1)) σ) 8 η B k →
      LocalSquareFactors (fun z : Fin 2 → ℂ ↦
        horizontalMonicValue (p (((σ * (ρ : ℝ) : ℝ) : ℂ) * z 1)) (z 0))
        (1/4) (σ^4 * η) K (2 + (2*m)^2) := by
  obtain ⟨δ,K,hδ,hK,hδeq,hKeq,H⟩ := finite_centered_rectangle_controlled m (show 0 ≤ 10*(B+1) by positivity)
  refine ⟨δ/2,K,by positivity,hK,by rw [hδeq]; ring,hKeq,?_⟩
  intro p c σ η ρ hc hσ hσ₁ hρ hcoeff hη hηδ hp hr k hk hf
  let b := (σ : ℂ)^4 * (η : ℂ)
  let a (y : ℂ) := p y + Pi.single 0 b
  have ha : AnalyticOnNhd ℂ a (ball 0 1) := fun y hy ↦ (hp y hy).add analyticAt_const
  have hreal (y : ℂ) (hy : ‖y‖ ≤ 1) (i : Fin 4) : conj (a (conj y) i) = a y i := by
    by_cases hi : i = 0 <;> simp [a, Pi.single_apply, b, hr y hy, hi]
  have hrow : ‖(Pi.single 0 (η : ℂ) : Fin 4 → ℂ)‖ ≤ η := by
    apply (pi_norm_le_iff_of_nonneg hη).mpr
    intro i
    by_cases hi : i = 0 <;> simp [Pi.single_apply, hi, Complex.norm_real, Real.norm_of_nonneg hη, hη]
  have hsmall : ‖scaledCoefficients c σ (a 0)‖ ≤ δ := by
    rw [show scaledCoefficients c σ (a 0) = _ from scale_add_constant (p 0) c σ η hσ]
    exact (norm_add_le ..).trans ((add_le_add hcoeff hrow).trans (by linarith only [hηδ]))
  obtain ⟨F,hF,he⟩ := local_square_wiener_padded (by norm_num : (0 : ℝ) < 8) hB hk hf
  have hmatch (x : Fin 2 → ℝ) (hx : ‖x‖ < 1) :
      normalizedResidual (fun z : Fin 2 → ℂ ↦ horizontalTranslatedMonic a c (z 0,z 1)) σ (realSlice x) =
        ∑ i, (wienerEval (F i) ((x 0 : ℂ), (x 1 : ℂ)))^2 := by
    rw [← he x hx]
    norm_num only [show (8 : ℝ)/8 = 1 by norm_num, Complex.ofReal_one, one_smul]
    simp only [normalizedResidual, horizontalTranslatedMonic, a, horizontalMonicValue_addConstant, b,
      Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow]
    have hn : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
    field_simp
  have hF' (i) : ‖F i‖ ≤ 10*(B+1) := (hF i).trans (mul_le_mul_of_nonneg_left
    (by nlinarith only [Real.sq_sqrt hB,sq_nonneg (Real.sqrt B-1/2)]) (by norm_num))
  obtain ⟨u,hu,hs⟩ := H a c ρ hc hσ hσ₁ (by linarith) hsmall ha hreal F hF' hmatch
  refine ⟨u,hu,?_⟩
  intro x hx
  obtain ⟨hur,heq⟩ := hs x hx
  exact ⟨hur,by simpa only [a,horizontalMonicValue_addConstant,b,Complex.ofReal_zero,add_zero,
    Complex.ofReal_mul,Complex.ofReal_pow] using heq⟩

theorem shifted_centered_rectangle (m : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧ ∀ (p : ℂ → Fin 4 → ℂ) {c σ η : ℝ} (ρ : DiskCompression),
      |c| ≤ 1/2 → 0 < σ → σ ≤ 1 → (ρ : ℝ) ≤ ε → ‖scaledCoefficients c σ (p 0)‖ ≤ ε →
      0 ≤ η → η ≤ ε → AnalyticOnNhd ℂ p (ball 0 1) →
      (∀ y : ℂ, ‖y‖ ≤ 1 → ∀ i, conj (p (conj y) i) = p y i) → ∀ {k : ℕ}, k ≤ m →
      LocalSquareFactors (normalizedResidual (fun z : Fin 2 → ℂ ↦
        horizontalTranslatedMonic p c (z 0, z 1)) σ) 8 η B k →
      LocalSquareFactors (fun z : Fin 2 → ℂ ↦
        horizontalMonicValue (p (((σ * (ρ : ℝ) : ℝ) : ℂ) * z 1)) (z 0))
        (1/4) (σ^4 * η) K (2 + (2*m)^2) := by
  obtain ⟨ε,K,hε,hK,_,_,H⟩ := shifted_centered_rectangle_controlled m hB
  exact ⟨ε,K,hε,hK,H⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalSquareExtension
