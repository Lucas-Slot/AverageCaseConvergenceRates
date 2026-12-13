import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalSquareAxisJets

/-! Quantitative control of the first factor rows at an approximate horizontal
fourfold zero. The estimates are uniform as the number of factors grows. -/

noncomputable section

open Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalSquareExtension

theorem norm_dot_le_card_sup {ι K : Type*} [Fintype ι] [NormedField K] (v w : ι → K) :
    ‖v ⬝ᵥ w‖ ≤ (Fintype.card ι : ℝ)*‖v‖*‖w‖ := by
  calc
    ‖v ⬝ᵥ w‖ ≤ ∑ i, ‖v i*w i‖ := norm_sum_le ..
    _ ≤ ∑ _i : ι, ‖v‖*‖w‖ := sum_le_sum fun i _ ↦ by
      rw [norm_mul]
      exact mul_le_mul (norm_le_pi_norm v i) (norm_le_pi_norm w i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [mul_assoc]

private theorem sup_le_of_real_dot {ι : Type*} [Fintype ι] {v : ι → ℝ} {a : ℝ}
    (ha : 0 ≤ a) (h : v ⬝ᵥ v ≤ a^2) : ‖v‖ ≤ a := by
  apply (pi_norm_le_iff_of_nonneg ha).mpr
  intro i
  apply (sq_le_sq₀ (norm_nonneg _) ha).mp
  have hh : v i*v i ≤ v ⬝ᵥ v := single_le_sum (f := fun j ↦ v j*v j) (fun j _ ↦ mul_self_nonneg _) (mem_univ i)
  rw [Real.norm_eq_abs,sq_abs,pow_two]
  exact hh.trans h

/-- Fourth-power tolerance in the four square moments forces a small constant
and linear row, an almost unit quadratic row, and an almost orthogonal cubic row. -/
theorem jets_of_small_moment_error {ι : Type*} [Fintype ι] (g : FiniteAxisJets ι)
    {T b : ℝ} (hT : 1 ≤ T) (hc : (Fintype.card ι : ℝ) ≤ T) (hg : ‖g‖ ≤ T)
    (hb : 0 ≤ b) (hb₁ : b ≤ 1) (herr : axisMomentError g ≤ b^4) :
    ‖g 0‖ ≤ b^2 ∧ ‖g 1‖ ≤ 2*T*b ∧
      |g 2 ⬝ᵥ g 2-1| ≤ 7*T^3*b ∧ |g 3 ⬝ᵥ g 2| ≤ 4*T^3*b := by
  have hT₀ := zero_le_one.trans hT
  have row (j : Fin 6) := (norm_le_pi_norm g j).trans hg
  have mom (j : Fin 4) := (norm_le_pi_norm (squareMoments g-targetMoments) j).trans herr
  have m₀ : |g 0 ⬝ᵥ g 0| ≤ b^4 := by simpa [squareMoments,targetMoments] using mom 0
  have m₁ : |2*(g 0 ⬝ᵥ g 2)+g 1 ⬝ᵥ g 1| ≤ b^4 := by simpa [squareMoments,targetMoments] using mom 1
  have m₂ : |2*(g 0 ⬝ᵥ g 4)+2*(g 1 ⬝ᵥ g 3)+g 2 ⬝ᵥ g 2-1| ≤ b^4 := mom 2
  have m₃ : |2*(g 0 ⬝ᵥ g 5)+2*(g 1 ⬝ᵥ g 4)+2*(g 2 ⬝ᵥ g 3)| ≤ b^4 := by
    simpa [squareMoments,targetMoments] using mom 3
  have h₀ : ‖g 0‖ ≤ b^2 := sup_le_of_real_dot (sq_nonneg b) (by nlinarith only [(abs_le.mp m₀).2])
  have dot₀ (j : Fin 6) : |g 0 ⬝ᵥ g j| ≤ T^2*b^2 := calc
    _ ≤ (Fintype.card ι : ℝ)*‖g 0‖*‖g j‖ := norm_dot_le_card_sup ..
    _ ≤ T*b^2*T := by gcongr <;> first | exact hc | exact h₀ | exact row j
    _ = _ := by ring
  have h₄₂ : b^4 ≤ b^2 := pow_le_pow_of_le_one hb hb₁ (by decide : 2 ≤ 4)
  have ht₂ : b^2 ≤ T^2*b^2 := le_mul_of_one_le_left (sq_nonneg _) (by nlinarith only [hT,sq_nonneg (T-1)])
  have h₁ : ‖g 1‖ ≤ 2*T*b := sup_le_of_real_dot (by positivity) (by
    nlinarith only [(abs_le.mp m₁).2,(abs_le.mp (dot₀ 2)).1,h₄₂,ht₂])
  have dot₁ (j : Fin 6) : |g 1 ⬝ᵥ g j| ≤ 2*T^3*b := calc
    _ ≤ (Fintype.card ι : ℝ)*‖g 1‖*‖g j‖ := norm_dot_le_card_sup ..
    _ ≤ T*(2*T*b)*T := by gcongr <;> first | exact hc | exact h₁ | exact row j
    _ = _ := by ring
  have hb₂ : b^2 ≤ b := by simpa only [pow_one] using pow_le_pow_of_le_one hb hb₁ (by decide : 1 ≤ 2)
  have h₂₃ : T^2*b^2 ≤ T^3*b := mul_le_mul (pow_le_pow_right₀ hT (by decide : 2 ≤ 3)) hb₂ (sq_nonneg _) (by positivity)
  have h₄₃ := h₄₂.trans (ht₂.trans h₂₃)
  refine ⟨h₀,h₁,abs_le.mpr ⟨?_,?_⟩,?_⟩
  · linarith only [(abs_le.mp m₂).1,(abs_le.mp (dot₀ 4)).2,(abs_le.mp (dot₁ 3)).2,h₂₃,h₄₃]
  · linarith only [(abs_le.mp m₂).2,(abs_le.mp (dot₀ 4)).1,(abs_le.mp (dot₁ 3)).1,h₂₃,h₄₃]
  rw [dotProduct_comm (g 3)]
  have hnon := mul_nonneg (pow_nonneg hT₀ 3) hb
  apply abs_le.mpr
  constructor
  · linarith only [(abs_le.mp m₃).1,(abs_le.mp (dot₀ 5)).2,(abs_le.mp (dot₁ 4)).2,h₂₃,h₄₃,hnon]
  · linarith only [(abs_le.mp m₃).2,(abs_le.mp (dot₀ 5)).1,(abs_le.mp (dot₁ 4)).1,h₂₃,h₄₃,hnon]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalSquareExtension
