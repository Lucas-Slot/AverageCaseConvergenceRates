import Mathlib.Tactic

/-! A quantitative real positivity test for the normalized stopping family. -/

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- At the two radii `t` and `t/2`, positivity controls both odd coefficients
independently. A uniform fourth-order Taylor bound suffices. -/
theorem positive_cubic_coefficients {b₀ b₁ b₂ b₃ K t : ℝ} (ht : 0 < t) (hK : 0 ≤ K)
    (hb : ∀ u : ℝ, |u| ≤ t → 0 ≤ b₀ + b₁*u + b₂*u^2 + b₃*u^3 + K*u^4)
    (hval : b₀ ≤ t^4) (hcurv : b₂ ≤ t^2) :
    |b₁| ≤ 3*(K+2)*t^3 ∧ |b₂| ≤ (K+2)*t^2 ∧ |b₃| ≤ 4*(K+2)*t := by
  have ht₂ : 0 ≤ t^2 := sq_nonneg _
  have ht₄ : 0 ≤ t^4 := by positivity
  have hKt : 0 ≤ K*t^4 := mul_nonneg hK ht₄
  have hbt : b₂*t^2 ≤ t^4 := by
    nlinarith only [mul_le_mul_of_nonneg_right hcurv ht₂]
  have hp := hb t (by simp [abs_of_pos ht])
  have hm := hb (-t) (by simp [abs_of_pos ht])
  have hhalf : |t/2| ≤ t := by rw [abs_of_pos (by positivity)]; linarith
  have hp' := hb (t/2) hhalf
  have hm' := hb (-(t/2)) (by simpa using hhalf)
  have ho : -(K+2)*t^4 ≤ b₁*t+b₃*t^3 ∧ b₁*t+b₃*t^3 ≤ (K+2)*t^4 := by
    constructor <;> nlinarith only [hp,hm,hval,hbt]
  have ho' : -(K+2)*t^4 ≤ b₁*(t/2)+b₃*(t/2)^3 ∧ b₁*(t/2)+b₃*(t/2)^3 ≤ (K+2)*t^4 := by
    constructor <;> nlinarith only [hp',hm',hval,hbt,hKt,ht₄]
  refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩
  · apply le_of_mul_le_mul_right _ ht
    nlinarith only [ho.2, ho'.1]
  · apply le_of_mul_le_mul_right _ ht
    nlinarith only [ho.1, ho'.2]
  · apply le_of_mul_le_mul_right _ (sq_pos_of_pos ht)
    nlinarith only [hp,hm,hval,ht₄]
  · nlinarith only [hcurv,ht₂,mul_nonneg hK ht₂]
  · apply le_of_mul_le_mul_right _ (pow_pos ht 3)
    nlinarith only [ho.1, ho'.2]
  · apply le_of_mul_le_mul_right _ (pow_pos ht 3)
    nlinarith only [ho.2, ho'.1]

/-- A normalized directional Taylor jet forces either a positive value or a direction
of positive curvature, uniformly over a family with bounded fourth remainder. -/
theorem normalized_cubic_split {I : Type*} {b₀ K t : ℝ} (b₁ b₂ b₃ : I → ℝ)
    (ht : 0 < t) (ht₁ : t ≤ 1) (hK : 0 ≤ K) (hsmall : 4*(K+2)*t < 1)
    (hb : ∀ i (u : ℝ), |u| ≤ t → 0 ≤ b₀ + b₁ i*u + b₂ i*u^2 + b₃ i*u^3 + K*u^4)
    (hn : 1 ≤ b₀ ∨ ∃ i, 1 ≤ |b₁ i| ∨ 1 ≤ |b₂ i| ∨ 1 ≤ |b₃ i|) :
    t^4 < b₀ ∨ ∃ i, t^2 < b₂ i := by
  by_contra! h
  have ht₂ : t^2 ≤ t := by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht₁)]
  have ht₃ : t^3 ≤ t := (pow_le_pow_of_le_one ht.le ht₁ (by decide : 1 ≤ 3)).trans_eq (pow_one t)
  have ht₄ : t^4 ≤ t := (pow_le_pow_of_le_one ht.le ht₁ (by decide : 1 ≤ 4)).trans_eq (pow_one t)
  have ht' : t < 1 := by nlinarith [mul_nonneg hK ht.le]
  rcases hn with h₀ | ⟨i,hi⟩
  · linarith [h.1]
  · obtain ⟨h₁,h₂,h₃⟩ := positive_cubic_coefficients ht hK (hb i) h.1 (h.2 i)
    rcases hi with hh | hh | hh
    · nlinarith [mul_le_mul_of_nonneg_left ht₃ (by positivity : 0 ≤ 3*(K+2)), mul_nonneg hK ht.le]
    · nlinarith [mul_le_mul_of_nonneg_left ht₂ (by positivity : 0 ≤ K+2), mul_nonneg hK ht.le]
    · linarith

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
