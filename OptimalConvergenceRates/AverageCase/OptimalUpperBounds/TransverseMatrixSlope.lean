import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TransverseHessianMean

/-! Scalar positivity tests used to estimate the linear matrix entry near
the transverse quadratic minimum. All tests are in a fixed real interval. -/

noncomputable section

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem transverse_quadratic_derivative {P b a M D : ℝ} (hP : 0 < P) (hPM : P ≤ M) (hD : 0 ≤ D)
    (ha : a ≤ D) (hn : ∀ x : ℝ, |x| ≤ 1 → 0 ≤ P+b*x+a*x^2) :
    |b| ≤ (1+D+M)*Real.sqrt P := by
  let s := Real.sqrt P
  have hs : 0 < s := Real.sqrt_pos.mpr hP
  have hs₂ : s^2=P := Real.sq_sqrt hP.le
  have H (t : ℝ) (ht : 0 ≤ t) (ht₁ : t ≤ 1) : |b| *t ≤ P+D*t^2 := by
    have Hpos := hn t (by rwa [abs_of_nonneg ht])
    have Hneg := hn (-t) (by rwa [abs_neg,abs_of_nonneg ht])
    rw [← show |b*t|=|b| *t by rw [abs_mul,abs_of_nonneg ht]]
    apply abs_le.mpr ⟨?_,?_⟩
    all_goals nlinarith only [Hpos,Hneg,mul_le_mul_of_nonneg_right ha (sq_nonneg t)]
  by_cases h : s ≤ 1
  · apply le_of_mul_le_mul_right (a := s) _ hs
    nlinarith only [H s hs.le h,hs₂,mul_nonneg (hP.le.trans hPM) (sq_nonneg s)]
  · have hh := H 1 zero_le_one le_rfl
    have hpos : 0 ≤ 1+D+M := by linarith only [hPM,hP,hD]
    have h' := le_mul_of_one_le_right hpos (le_of_not_ge h)
    change |b| ≤ (1+D+M)*s
    linarith only [hh,h',hPM]

theorem transverse_symmetric_slope {B C P b a E V τ : ℝ} (h : ℝ) (hh : 0 ≤ h) (hh₁ : h ≤ 1)
    (hn : ∀ x : ℝ, |x| ≤ 1 → 0 ≤ C+x*B+x^2*(P+b*x+a*x^2)+E*τ*x^2+E*τ^2*|x|+V*τ^3) :
    |B| *h ≤ C+P*h^2+|b| *h^3+|a| *h^4+E*τ*h^2+E*τ^2*h+V*τ^3 := by
  have hp := hn h (by rwa [abs_of_nonneg hh])
  have hm := hn (-h) (by rwa [abs_neg,abs_of_nonneg hh])
  rw [abs_of_nonneg hh] at hp
  rw [abs_neg,abs_of_nonneg hh] at hm
  have ha := mul_le_mul_of_nonneg_right (le_abs_self a) (pow_nonneg hh 4)
  have hbpos := mul_le_mul_of_nonneg_right (le_abs_self b) (pow_nonneg hh 3)
  have hbneg := mul_le_mul_of_nonneg_right (neg_abs_le b) (pow_nonneg hh 3)
  rcases le_total 0 B with hB|hB
  · rw [abs_of_nonneg hB]; linarith only [hm,ha,hbneg]
  · rw [abs_of_nonpos hB]; linarith only [hp,ha,hbpos]

theorem transverse_matrix_linear_bound {B C P b a τ K D E V G : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1)
    (hP : τ ≤ P) (hD : 0 ≤ D) (hE : 0 ≤ E) (hV : 0 ≤ V) (hG : 0 ≤ G)
    (hC : C ≤ K*τ^2) (ha : |a| ≤ D) (hb : |b| ≤ G*Real.sqrt P)
    (hn : ∀ x : ℝ, |x| ≤ 1 → 0 ≤ C+x*B+x^2*(P+b*x+a*x^2)+E*τ*x^2+E*τ^2*|x|+V*τ^3) :
    |B| ≤ (K+1+G+D+2*E+V)*τ*Real.sqrt P := by
  let s := Real.sqrt P
  let h := τ/s
  have hs : 0 < s := Real.sqrt_pos.mpr (hτ.trans_le hP)
  have hs₂ : s^2=P := Real.sq_sqrt (hτ.le.trans hP)
  have hh : 0 < h := div_pos hτ hs
  have hhs : h*s=τ := div_mul_cancel₀ _ hs.ne'
  have hhs' : h ≤ s := (div_le_iff₀ hs).mpr (by nlinarith only [hs₂,hP])
  have hh₂ : h^2 ≤ τ := by nlinarith only [mul_le_mul_of_nonneg_left hhs' hh.le,hhs]
  have hh₁ : h ≤ 1 := by
    apply (sq_le_sq₀ hh.le zero_le_one).mp
    simpa only [one_pow] using hh₂.trans hτ₁
  have hph : P*h^2=τ^2 := by rw [←hs₂,←hhs]; ring
  have h₃ : s*h^3 ≤ τ^2 := calc
    _ = τ*h^2 := by rw [←hhs]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hh₂ hτ.le).trans_eq (by ring)
  have h₄ : h^4 ≤ τ^2 := by
    simpa only [←pow_mul] using pow_le_pow_left₀ (sq_nonneg h) hh₂ 2
  have hτ₃ : τ^3 ≤ τ^2 := by
    rw [pow_succ]; exact mul_le_of_le_one_right (sq_nonneg τ) hτ₁
  have H := transverse_symmetric_slope h hh.le hh₁ hn
  have hbh := (mul_le_mul_of_nonneg_right hb (pow_nonneg hh.le 3)).trans
    ((mul_assoc G s (h^3)).le.trans (mul_le_mul_of_nonneg_left h₃ hG))
  have hah := mul_le_mul ha h₄ (pow_nonneg hh.le _) hD
  have heh := mul_le_mul_of_nonneg_left hh₂ (mul_nonneg hE hτ.le)
  have heh' := mul_le_of_le_one_right (mul_nonneg hE (sq_nonneg τ)) hh₁
  have hvh := mul_le_mul_of_nonneg_left hτ₃ hV
  have H' : |B| *h ≤ (K+1+G+D+2*E+V)*τ^2 := by
    nlinarith only [H,hC,hph,hbh,hah,heh,heh',hvh]
  apply le_of_mul_le_mul_right (a := h) _ hh
  change |B| *h ≤ (K+1+G+D+2*E+V)*τ*s*h
  calc _ ≤ _ := H'
       _ = _ := by rw [←hhs]; ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
