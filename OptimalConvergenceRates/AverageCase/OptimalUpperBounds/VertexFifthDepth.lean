import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexEvenQuartic
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexRealLineJets

/-! The three-pair test at the depth-dependent radius, and the symmetric
test for negative depth. Both estimates hold for the same failed weak line. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem vertex_depth_fifth (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hp : HasFPowerSeriesAt P.f p 0) {D K τ S : ℝ} (hD : 1 ≤ D) (hK : 0 ≤ K) (hτ : 0 < τ)
    (hS : 0 < S) (hSD : S ≤ D) (hL : (1/(P.L : ℝ)) ≤ D*τ)
    (htail : 2*P.K/(P.L : ℝ)^2 ≤ D*τ^2) :
    let j := vertexJetCoeff p
    |j 0 0| ≤ K*S^2 → |j 0 2| ≤ K*S^2 → |j 0 4| ≤ S^2 → |j 0 5| ≤ K*S^2 →
      |j 0 5| ≤ 1024*D^2*(2*K+1+D)*τ*S := by
  intro j h₀ h₂ h₄ h₅
  have hD₀ := zero_lt_one.trans_le hD
  have hR : 0 < (P.L : ℝ) := P.radius_pos
  let A := 2*D^2
  let s := S/(A*τ)
  have hA : 1 ≤ A := by dsimp [A]; linarith only [one_le_pow₀ (n := 2) hD]
  have hA₀ := zero_lt_one.trans_le hA
  have hs : 0 < s := div_pos hS (mul_pos hA₀ hτ)
  have he : s*(A*τ)=S := div_mul_cancel₀ _ (mul_pos hA₀ hτ).ne'
  have hsmall : τ*s ≤ S := by
    have hh := le_mul_of_one_le_left (mul_nonneg hτ.le hs.le) hA
    nlinarith only [he,hh]
  have hscale : s ≤ (P.L : ℝ)/2 := by
    have hrad := (div_le_iff₀ hR).mp hL
    have hh := mul_le_mul_of_nonneg_left hrad hD₀.le
    change S/(A*τ) ≤ _
    rw [div_le_iff₀ (mul_pos hA₀ hτ)]
    dsimp only [A]
    nlinarith only [hh,hSD]
  by_cases hs₁ : 1 ≤ s
  · have hdir : ‖(![0,1] : Fin 2 → ℝ)‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr; intro i; fin_cases i <;> norm_num
    have H := (positive_fifth_family_test P.radius_pos P.bound_nonneg P.family hp ![0,1] hdir hs.le hscale).2.2
    simp only [vertex_axis_coeff,abs_mul,abs_pow,abs_of_pos hs] at H
    change |j 0 5| *s^5 ≤ 512*(|j 0 0|+|j 0 2| *s^2+|j 0 4| *s^4+(2*P.K/(P.L : ℝ)^2)*s^6) at H
    have h₀' := h₀.trans (le_mul_of_one_le_right (mul_nonneg hK (sq_nonneg S)) (one_le_pow₀ (n := 4) hs₁))
    have h₂' := mul_le_mul h₂ (pow_le_pow_right₀ hs₁ (by decide : 2 ≤ 4)) (sq_nonneg s) (mul_nonneg hK (sq_nonneg S))
    have h₄' := mul_le_mul_of_nonneg_right h₄ (pow_nonneg hs.le 4)
    have h₆' : (2*P.K/(P.L : ℝ)^2)*s^6 ≤ D*S^2*s^4 := by
      apply (mul_le_mul_of_nonneg_right htail (pow_nonneg hs.le 6)).trans
      have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hτ.le hs.le) hsmall 2)
        (by positivity : 0 ≤ D*s^4)
      nlinarith only [hh]
    have htotal : |j 0 5| *s^5 ≤ 512*(2*K+1+D)*S^2*s^4 := by nlinarith only [H,h₀',h₂',h₄',h₆']
    apply le_of_mul_le_mul_right (a := s^5) _ (pow_pos hs 5)
    apply htotal.trans_eq
    have ha : 1024*D^2=512*A := by dsimp [A]; ring
    rw [ha]
    linear_combination -(512*(2*K+1+D)*S*s^4)*he
  · have hS' : S ≤ A*τ := by
      have hh := mul_le_mul_of_nonneg_right (le_of_not_ge hs₁) (mul_nonneg hA₀.le hτ.le)
      rwa [he,one_mul] at hh
    have hK' : K ≤ 512*(2*K+1+D) := by linarith only [hK,hD]
    have hh := mul_le_mul hK' (mul_le_mul_of_nonneg_right hS' hS.le)
      (mul_nonneg hS.le hS.le) (by positivity : 0 ≤ 512*(2*K+1+D))
    apply h₅.trans
    dsimp only [A] at hh
    nlinarith only [hh]

theorem vertex_depth_tests (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hp : HasFPowerSeriesAt P.f p 0) {D K τ : ℝ} (hD : 1 ≤ D) (hK : 1 ≤ K) (hτ : 0 < τ) (hτ₁ : τ ≤ 1)
    (hL : 1/(P.L : ℝ)^2 ≤ D*τ^2) (htail : 2*P.K/(P.L : ℝ)^2 ≤ D*τ^2) (hbd : |vertexJetCoeff p 0 4| ≤ D) :
    let j := vertexJetCoeff p
    let a := j 0 4
    vertexLineJetMass j ≤ K*(|a|+τ^2) →
    max (-a) 0 ≤ (1+(8192+64*D)*((2*(K+1))^2))*D*τ^2 ∧
    |j 0 5| ≤ 1024*(D+1)^2*(2*K+1+(D+1))*τ*Real.sqrt (|a|+τ^2) := by
  intro j a hJ
  let S := Real.sqrt (|a|+τ^2)
  have hD₀ := zero_lt_one.trans_le hD
  have hK₀ := zero_lt_one.trans_le hK
  have hS : 0 < S := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (abs_nonneg _) (sq_pos_of_pos hτ))
  have hsq : S^2=|a|+τ^2 := Real.sq_sqrt (by positivity)
  have Hj : (j 1 1)^2+(j 1 0)^2+|j 0 0|+(|j 0 1|+|j 0 3|+|j 0 5|)+|j 0 2| ≤ K*S^2 := by
    rw [hsq]; exact hJ
  have h₀ : |j 0 0| ≤ K*S^2 := by
    linarith only [Hj,sq_nonneg (j 1 1),sq_nonneg (j 1 0),abs_nonneg (j 0 1),abs_nonneg (j 0 3),
      abs_nonneg (j 0 5),abs_nonneg (j 0 2)]
  have h₂ : |j 0 2| ≤ K*S^2 := by
    linarith only [Hj,sq_nonneg (j 1 1),sq_nonneg (j 1 0),abs_nonneg (j 0 0),abs_nonneg (j 0 1),
      abs_nonneg (j 0 3),abs_nonneg (j 0 5)]
  have h₅ : |j 0 5| ≤ K*S^2 := by
    linarith only [Hj,sq_nonneg (j 1 1),sq_nonneg (j 1 0),abs_nonneg (j 0 0),abs_nonneg (j 0 1),
      abs_nonneg (j 0 3),abs_nonneg (j 0 2)]
  constructor
  · by_cases hab : a ≤ 0
    · let u := 2*(K+1)
      have hdτ := le_mul_of_one_le_left (sq_nonneg τ) hD
      have hKs : K*S^2 ≤ K*(|a|+D*τ^2) := by rw [hsq]; gcongr
      have H := vertex_negative_quartic hp hK hD₀.le (mul_nonneg hD₀.le (sq_nonneg τ)) htail hab hbd
        ((le_abs_self _).trans (h₀.trans hKs)) (h₂.trans hKs)
      change |a| ≤ (1+8192*u^2)*(D*τ^2)+64*D*u^2/(P.L : ℝ)^2 at H
      rw [max_eq_left (neg_nonneg.mpr hab),←abs_of_nonpos hab]
      have h := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ 64*D*u^2)
      rw [mul_one_div] at h
      change |a| ≤ (1+(8192+64*D)*u^2)*D*τ^2
      nlinarith only [H,h]
    · rw [max_eq_right (by linarith only [le_of_not_ge hab])]
      positivity
  · have hR : 0 < (P.L : ℝ) := P.radius_pos
    have hinv : 1/(P.L : ℝ) ≤ (D+1)*τ := by
      apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (mul_nonneg (by positivity) hτ.le)
      rw [div_pow,one_pow,mul_pow]
      exact hL.trans (mul_le_mul_of_nonneg_right (by nlinarith only [hD,sq_nonneg D] : D ≤ (D+1)^2) (sq_nonneg τ))
    have hS' : S ≤ D+1 := by
      apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
      rw [hsq]
      have hτ' := pow_le_one₀ hτ.le hτ₁ (n := 2)
      change |a| ≤ D at hbd
      nlinarith only [hbd,hτ',hD,sq_nonneg D]
    exact vertex_depth_fifth P hp (by linarith only [hD] : 1 ≤ D+1) hK₀.le hτ hS hS' hinv
      (htail.trans (mul_le_mul_of_nonneg_right (by linarith : D ≤ D+1) (sq_nonneg _)))
      h₀ h₂ (by rw [hsq]; exact le_add_of_nonneg_right (sq_nonneg _)) h₅

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
