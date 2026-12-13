import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PositiveFifthTest

/-! Longitudinal Taylor bounds at a real vertex. Two applications of the
six-point positivity test first absorb the vertex height and then make the
cubic and fifth coefficients small relative to the weak quadratic. -/

noncomputable section

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem vertex_longitudinal_samples {n : ℕ} (P : TaylorParent n)
    {p : FormalMultilinearSeries ℂ (Fin n → ℂ) ℂ} (hp : HasFPowerSeriesAt P.f p 0)
    (v : Fin n → ℝ) (hv : ‖v‖ ≤ 1) {s t : ℝ} (hs : 1 ≤ s) (hL : s ≤ (P.L : ℝ)/2) :
    let b := directionalCoeff p (realSlice v)
    let B := max |b 2| t
    |b 4| ≤ t → 2*P.K/(P.L : ℝ)^2 ≤ t →
    (|b 1|+|b 3|+|b 5|)*s ≤ 1536*(|b 0|+3*B*s^6) ∧
    (|b 3|+|b 5|)*s^3 ≤ 1024*(|b 0|+B*s^2+2*t*s^6) := by
  intro b B h₄ ht
  have hs₀ := zero_le_one.trans hs
  have ht₀ := (abs_nonneg _).trans h₄
  have hB := le_max_left |b 2| t
  have htB := le_max_right |b 2| t
  let M := |b 0|+|b 2| *s^2+|b 4| *s^4+(2*P.K/(P.L : ℝ)^2)*s^6
  obtain ⟨h₁,h₃,h₅⟩ := positive_fifth_family_test P.radius_pos P.bound_nonneg P.family hp v hv hs₀ hL
  change |b 1*s| ≤ 512*M at h₁
  change |b 3*s^3| ≤ 512*M at h₃
  change |b 5*s^5| ≤ 512*M at h₅
  simp only [abs_mul,abs_pow,abs_of_nonneg hs₀] at h₁ h₃ h₅
  have grow (i j : ℕ) (h : i ≤ j) : s^i ≤ s^j := pow_le_pow_right₀ hs h
  have hM : M ≤ |b 0|+B*s^2+2*t*s^6 := by
    have h₂ := mul_le_mul_of_nonneg_right hB (pow_nonneg hs₀ 2)
    have h₄' := mul_le_mul h₄ (grow 4 6 (by decide)) (pow_nonneg hs₀ _) ht₀
    have h₆ := mul_le_mul_of_nonneg_right ht (pow_nonneg hs₀ 6)
    dsimp [M,B]
    linarith only [h₂,h₄',h₆]
  have hM' : M ≤ |b 0|+3*B*s^6 := by
    apply hM.trans
    have h₂ := mul_le_mul_of_nonneg_left (grow 2 6 (by decide)) ((abs_nonneg _).trans hB)
    have h₆ := mul_le_mul_of_nonneg_right htB (pow_nonneg hs₀ 6)
    dsimp [B]
    linarith only [h₂,h₆]
  have h₁₃ : s ≤ s^3 := by simpa using grow 1 3 (by decide)
  have h₁₅ : s ≤ s^5 := by simpa using grow 1 5 (by decide)
  constructor
  · have e₃ := mul_le_mul_of_nonneg_left h₁₃ (abs_nonneg (b 3))
    have e₅ := mul_le_mul_of_nonneg_left h₁₅ (abs_nonneg (b 5))
    linarith only [h₁,h₃,h₅,hM',e₃,e₅]
  · have e₅ := mul_le_mul_of_nonneg_left (grow 3 5 (by decide)) (abs_nonneg (b 5))
    linarith only [h₃,h₅,hM,e₅]

/-- At the first radius the contribution of the height in the odd sample
test is absorbed by the contact estimate. -/
theorem vertex_longitudinal_absorption {K m b S B : ℝ} (hK : 1 ≤ K) (hm : 0 ≤ m)
    (hB : 0 ≤ B) (hcontact : b^2+m ≤ K*(S+B))
    (hs : S*(4096*K) ≤ 1536*(m+3*B*(4096*K)^6)) :
    b^2+m+S ≤ 8*K*(1+4608*(4096*K)^5)*B := by
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  let L := 4096*K
  let A := (1+4608*L^5)*B
  have hAB : B ≤ A := le_mul_of_one_le_left hB (le_add_of_nonneg_right (by dsimp [L]; positivity))
  have hA₀ := hB.trans hAB
  have H : K*S ≤ m/2+K*(A-B) := by
    apply le_of_mul_le_mul_left (a := 4096) _ (by norm_num)
    dsimp [A,L]
    nlinarith only [hs,hm]
  have hH : b^2+m ≤ 2*(K*A) := by linarith only [H,hcontact,sq_nonneg b]
  have hKA : A ≤ K*A := le_mul_of_one_le_left hA₀ hK
  have hKS : K*S ≤ 2*(K*A) := by
    nlinarith only [H,hH,sq_nonneg b,mul_nonneg hK₀.le hB]
  have hS : S ≤ 2*(K*A) := by
    by_cases h : 0 ≤ S
    · exact (le_mul_of_one_le_left h hK).trans hKS
    · exact (le_of_not_ge h).trans (by positivity)
  change b^2+m+S ≤ 8*K*(1+4608*L^5)*B
  nlinarith only [hH,hS,mul_nonneg hK₀.le hA₀,show K*A = K*(1+4608*L^5)*B by dsimp [A]; ring]

/-- At a second radius the cubic and fifth gains have a free inverse
power of the radius against the quadratic budget. -/
theorem vertex_longitudinal_refinement {s K m B t e₃ e₅ : ℝ} (hs : 1 ≤ s) (hK : 0 ≤ K)
    (hB : 0 ≤ B) (hm : m ≤ K*B)
    (h : (|e₃|+|e₅|)*s^3 ≤ 1024*(m+B*s^2+2*t*s^6)) :
    |e₃|+|e₅| ≤ 1024*(K+1)*B/s+2048*t*s^3 := by
  have hs₀ := zero_lt_one.trans_le hs
  have hh := le_mul_of_one_le_right (mul_nonneg hK hB) (one_le_pow₀ (n := 2) hs)
  apply le_of_mul_le_mul_right (a := s^3) _ (by positivity)
  have he : (1024*(K+1)*B/s+2048*t*s^3)*s^3 =
      1024*((K+1)*B*s^2+2*t*s^6) := by field_simp; ring
  rw [he]
  linarith only [h,hm,hh]

/-- The two tests on the same physical longitudinal line. The first
radius is polynomial in the contact constant. The refinement holds
at every radius covered by the parent chart. -/
theorem vertex_longitudinal_control {n : ℕ} (P : TaylorParent n)
    {p : FormalMultilinearSeries ℂ (Fin n → ℂ) ℂ} (hp : HasFPowerSeriesAt P.f p 0)
    (v : Fin n → ℝ) (hv : ‖v‖ ≤ 1) {K t a : ℝ} (hK : 1 ≤ K)
    (hL : 4096*K ≤ (P.L : ℝ)/2) :
    let b := directionalCoeff p (realSlice v)
    let B := max |b 2| t
    let D := 8*K*(1+4608*(4096*K)^5)
    |b 4| ≤ t → 2*P.K/(P.L : ℝ)^2 ≤ t →
    a^2+|b 0| ≤ K*(|b 1|+|b 3|+|b 5|+B) →
    a^2+|b 0|+(|b 1|+|b 3|+|b 5|) ≤ D*B ∧
    ∀ s : ℝ, 1 ≤ s → s ≤ (P.L : ℝ)/2 →
      |b 3|+|b 5| ≤ 1024*(D+1)*B/s+2048*t*s^3 := by
  intro b B D h₄ ht H
  have hB : 0 ≤ B := (abs_nonneg _).trans (le_max_left ..)
  have hc := (vertex_longitudinal_samples P hp v hv (by linarith only [hK]) hL h₄ ht).1
  have hh := vertex_longitudinal_absorption hK (abs_nonneg (b 0)) hB H hc
  change a^2+|b 0|+(|b 1|+|b 3|+|b 5|) ≤ D*B at hh
  refine ⟨hh,?_⟩
  intro s hs hsL
  have hm : |b 0| ≤ D*B := by
    linarith only [hh,sq_nonneg a,abs_nonneg (b 1),abs_nonneg (b 3),abs_nonneg (b 5)]
  apply vertex_longitudinal_refinement hs (by dsimp [D]; positivity) hB hm
  exact (vertex_longitudinal_samples P hp v hv hs hsL h₄ ht).2

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
