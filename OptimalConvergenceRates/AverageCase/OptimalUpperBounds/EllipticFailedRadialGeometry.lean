import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticFailedChordWindows

/-! The signed conic parameter belongs either to the smallest bin or to a
positive bin whose conic radius is comparable to the minimizing radius. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_chord_radius_cases {A W E τ u a : ℝ} (hA : 1 ≤ A) (hW : 0 ≤ W)
    (hτ : 0 < τ) (hu : 0 ≤ u) (hu₅ : u^5 ≤ E*τ) (hsmall : W*τ ≤ 1/2)
    (hr : max u (A*Real.sqrt τ) ≤ 1/4) (ha : |u^2-a| ≤ W*τ*(max u (A*Real.sqrt τ))^2) :
    (max u (A*Real.sqrt τ) = A*Real.sqrt τ ∧ |a| ≤ 2*A^2*τ) ∨
    (max u (A*Real.sqrt τ) = u ∧ 0 < a ∧ Real.sqrt a ≤ 1 ∧ u ≤ 2*Real.sqrt a ∧
      τ ≤ 4*(Real.sqrt a)^2 ∧ (Real.sqrt a)^5 ≤ 32*E*τ) := by
  let r := max u (A*Real.sqrt τ)
  have hA₀ := zero_lt_one.trans_le hA
  have hs := Real.sqrt_nonneg τ
  have hst := Real.sq_sqrt hτ.le
  have hr₀ : 0 ≤ r := hu.trans (le_max_left ..)
  have hh : |u^2-a| ≤ (1/2)*r^2 := ha.trans (mul_le_mul_of_nonneg_right hsmall (sq_nonneg r))
  have hl := (abs_le.mp hh).1
  have ht := (abs_le.mp hh).2
  by_cases h : u ≤ A*Real.sqrt τ
  · have he : r=A*Real.sqrt τ := max_eq_right h
    have hu₂ := pow_le_pow_left₀ hu h 2
    rw [he,mul_pow,hst] at hl ht
    rw [mul_pow,hst] at hu₂
    exact Or.inl ⟨he,abs_le.mpr ⟨by linarith only [ht,sq_nonneg u, mul_nonneg (sq_nonneg A) hτ.le],
      by linarith only [hl,hu₂, mul_nonneg (sq_nonneg A) hτ.le]⟩⟩
  · have h' := lt_of_not_ge h
    have he : r=u := max_eq_left h'.le
    rw [he] at hl ht
    have hu₀ := (mul_pos hA₀ (Real.sqrt_pos.mpr hτ)).trans h'
    have hpos : 0 < a := by linarith only [ht,sq_pos_of_pos hu₀]
    have hsa := Real.sq_sqrt hpos.le
    have hsa₀ := Real.sqrt_nonneg a
    have h₁ : u ≤ 2*Real.sqrt a := (sq_le_sq₀ hu (by positivity)).mp
      (by nlinarith only [hsa,ht,sq_nonneg u])
    have h₂ : Real.sqrt a ≤ 2*u := (sq_le_sq₀ hsa₀ (by positivity)).mp
      (by nlinarith only [hsa,hl,sq_nonneg u])
    have hu₄ := (le_max_left u (A*Real.sqrt τ)).trans hr
    have hτu := pow_le_pow_left₀ hs ((le_mul_of_one_le_left hs hA).trans h'.le) 2
    rw [hst] at hτu
    refine Or.inr ⟨he,hpos,by linarith only [h₂,hu₄],h₁,by nlinarith only [hτu,hsa,ht,sq_nonneg u],?_⟩
    nlinarith only [pow_le_pow_left₀ hsa₀ h₂ 5,hu₅]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
