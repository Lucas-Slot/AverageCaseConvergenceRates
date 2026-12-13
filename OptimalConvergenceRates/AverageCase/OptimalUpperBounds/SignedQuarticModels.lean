import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PositiveBinaryQuarticModels
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealQuarticRootFrame

/-! The three local models for a nonnegative binary quartic above the width floor. -/

noncomputable section

open Set Metric
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

inductive SignedQuarticModel (q : Fin 5 → ℝ) : Prop
  | realRoot (e : Fin 2 → ℝ) (unit : e 0^2+e 1^2=1)
      (root : binaryQuarticValue q (e 0) (e 1)=0)
  | squarefree (pos : ∀ z : Fin 2 → ℝ, z ≠ 0 → 0 < binaryQuarticValue q (z 0) (z 1))
      (regular : Squarefree (binaryQuarticPolynomial q))
  | square (b c : ℝ) (hc : 0 < c)
      (eqn : ∀ x y, binaryQuarticValue q x y = q 0*((x+b*y)^2+(c*y)^2)^2)

theorem signed_quartic_model {q : Fin 5 → ℝ} (h₀ : 0 < q 0)
    (hn : ∀ x y, 0 ≤ binaryQuarticValue q x y) : SignedQuarticModel q := by
  by_cases hp : ∀ z : Fin 2 → ℝ, z ≠ 0 → 0 < binaryQuarticValue q (z 0) (z 1)
  · rcases positive_binary_quartic_models h₀ hp with h | ⟨b,c,hc,h⟩
    · exact .squarefree hp h
    · exact .square b c hc h
  push Not at hp
  obtain ⟨z,hz,hneg⟩ := hp
  have hv := le_antisymm hneg (hn (z 0) (z 1))
  have hnorm : 0 < z 0^2 + z 1^2 := by
    by_contra! H
    apply hz
    have h₀' : z 0=0 := by nlinarith only [H,sq_nonneg (z 0),sq_nonneg (z 1)]
    have h₁' : z 1=0 := by nlinarith only [H,sq_nonneg (z 0),sq_nonneg (z 1)]
    ext i
    fin_cases i <;> assumption
  let s := Real.sqrt (z 0^2+z 1^2)
  have hs : 0 < s := Real.sqrt_pos.mpr hnorm
  have hs₂ : s^2 = z 0^2+z 1^2 := Real.sq_sqrt hnorm.le
  let e (i : Fin 2) := s⁻¹*z i
  apply SignedQuarticModel.realRoot e
  · change (s⁻¹*z 0)^2+(s⁻¹*z 1)^2=1
    rw [mul_pow,mul_pow,← mul_add,← hs₂,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hs.ne')]
  · change binaryQuarticValue q (s⁻¹*z 0) (s⁻¹*z 1) = 0
    rw [binaryQuarticValue_homogeneous,hv,mul_zero]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
