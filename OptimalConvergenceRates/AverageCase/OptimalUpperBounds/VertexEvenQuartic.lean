import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexLineEstimate

/-! Symmetric tests on the weak physical axis. At a negative quartic, the
bounded height and quadratic term can be absorbed at a polynomial radius. -/

noncomputable section

open Set Metric Complex Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem vertex_even_quartic_test (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hp : HasFPowerSeriesAt P.f p 0) {s : ℝ} (hs : 0 < s) (hL : s/(P.L : ℝ) ≤ 1/8) :
    let c := vertexJetCoeff p
    0 ≤ c 0 0+c 0 2*s^2+c 0 4*s^4+(8192*P.K/(P.L : ℝ)^2)*s^6 := by
  intro c
  let U := vertexSixthRemainder p s
  have hU := vertexSixthRemainder_bound P hp hs hL
  have hR : 0 < (P.L : ℝ) := P.radius_pos
  have hsL : s ≤ P.L := by have := (div_le_iff₀ hR).mp hL; linarith
  have hh (y : ℝ) (hy : |y| ≤ s) :
      0 ≤ c 0 0+vertexWeakValue c y+(8192*P.K/(P.L : ℝ)^2)*s^6 := by
    have hz : ‖(![0,y] : Fin 2 → ℝ)‖ ≤ s := by
      apply (pi_norm_le_iff_of_nonneg hs.le).mpr
      intro i; fin_cases i <;> simp [hy,hs.le]
    have hn := (Complex.nonneg_iff.mp (P.family.nonnegative ![0,y] (hz.trans hsL))).1
    change 0 ≤ (P.f (realSlice ![0,y])).re at hn
    have HE := vertex_frame_expansion P hp hs hL 0 y (by simpa using hs.le) hy
    change P.f (realSlice ![0,y]) = ((vertexRawCore c 0 y+vertexWeakValue c y : ℝ) : ℂ)+
      wienerEval U ((0 : ℂ)/s,(y : ℂ)/s)+(0 : ℂ)*_ at HE
    rw [HE] at hn
    simp only [zero_div,zero_mul,add_zero,Complex.add_re,Complex.ofReal_re,vertexRawCore,vertexPureValue,
      zero_pow,OfNat.ofNat_ne_zero,mul_zero] at hn
    have hz' : ‖((0 : ℂ),(y : ℂ)/s)‖ ≤ 1 := by
      apply max_le (by simp)
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_of_nonneg hs.le,div_le_one hs]
      exact hy
    have htail := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans ((wienerEval_norm U hz').trans hU))
    linarith only [hn,htail]
  have h₁ := hh s (by rw [abs_of_pos hs])
  have h₂ := hh (-s) (by rw [abs_neg,abs_of_pos hs])
  unfold vertexWeakValue at h₁ h₂
  linarith only [h₁,h₂]

theorem vertex_negative_quartic {P : TaylorParent 2} {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hp : HasFPowerSeriesAt P.f p 0) {K M t : ℝ} (hK : 1 ≤ K) (hM : 0 ≤ M) (ht : 0 ≤ t)
    (h₆ : 2*P.K/(P.L : ℝ)^2 ≤ t) (h₄ : vertexJetCoeff p 0 4 ≤ 0) (hbd : |vertexJetCoeff p 0 4| ≤ M)
    (h₀ : vertexJetCoeff p 0 0 ≤ K*(|vertexJetCoeff p 0 4|+t))
    (h₂ : |vertexJetCoeff p 0 2| ≤ K*(|vertexJetCoeff p 0 4|+t)) :
    let s := 2*(K+1)
    |vertexJetCoeff p 0 4| ≤ (1+8192*s^2)*t+64*M*s^2/(P.L : ℝ)^2 := by
  intro s
  let a := |vertexJetCoeff p 0 4|
  have ha : 0 ≤ a := abs_nonneg _
  have hk := zero_le_one.trans hK
  have hs : 1 ≤ s := by dsimp [s]; linarith only [hK]
  have hs₀ := zero_lt_one.trans_le hs
  have hR : 0 < (P.L : ℝ) := P.radius_pos
  by_cases hL : s/(P.L : ℝ) ≤ 1/8
  · have H := vertex_even_quartic_test P hp hs₀ hL
    have hh : vertexJetCoeff p 0 4 = -a := by dsimp [a]; rw [abs_of_nonpos h₄,neg_neg]
    dsimp only at H
    rw [hh] at H
    have htail : 8192*P.K/(P.L : ℝ)^2 ≤ 4096*t := by
      convert mul_le_mul_of_nonneg_left h₆ (by norm_num : (0 : ℝ) ≤ 4096) using 1 <;> ring
    have hsq : 1 ≤ s^2 := one_le_pow₀ hs
    have hsK : 4*K ≤ s^2 := by dsimp [s]; nlinarith only [sq_nonneg K,hK]
    have he : 2*K*(1+s^2) ≤ s^4 := by
      calc _ ≤ 4*K*s^2 := by nlinarith only [mul_le_mul_of_nonneg_left hsq hk]
           _ ≤ _ := (mul_le_mul_of_nonneg_right hsK (sq_nonneg s)).trans_eq (by ring)
    have hbound : a*s^4 ≤ K*(a+t)*(1+s^2)+4096*t*s^6 := by
      have hb := mul_le_mul_of_nonneg_right ((le_abs_self _).trans h₂) (sq_nonneg s)
      nlinarith only [H,h₀,hb,mul_le_mul_of_nonneg_right htail (pow_nonneg hs₀.le 6)]
    apply le_trans _ (le_add_of_nonneg_right (by positivity))
    apply le_of_mul_le_mul_right (a := s^4) _ (pow_pos hs₀ 4)
    nlinarith only [hbound,mul_le_mul_of_nonneg_right he (add_nonneg ha ht)]
  · have hh : (P.L : ℝ) < 8*s := by
      have H := (lt_div_iff₀ hR).mp (lt_of_not_ge hL)
      linarith only [H]
    have hpow := pow_le_pow_left₀ hR.le hh.le 2
    have hshort : M ≤ 64*M*s^2/(P.L : ℝ)^2 := by
      rw [le_div_iff₀ (pow_pos hR _)]
      exact (mul_le_mul_of_nonneg_left hpow hM).trans_eq (by ring)
    exact hbd.trans (hshort.trans (le_add_of_nonneg_left (by positivity)))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
