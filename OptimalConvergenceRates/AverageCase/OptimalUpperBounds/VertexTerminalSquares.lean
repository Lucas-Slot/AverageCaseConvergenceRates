import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StationaryTraceTaylor
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.DiskTwoSquares
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.LocalSquareFactors

/-! At the terminal pencil the univariate remainder is nonnegative up to
the accumulated tail. The vertex controls the short missing interval where
the real hyperbola escapes the rectangle. -/

noncomputable section
open Set Metric Complex
open scoped ComplexOrder
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem vertex_terminal_floor {C : ℝ → ℝ} {t b K ε : ℝ} (ht : 0 < t) (hK : 1 ≤ K)
    (hε : 0 ≤ ε) (hb : 64*K*|b| ≤ t)
    (htay : ∀ x : ℝ, |x| ≤ 1/4 → t^2 - K*t*|x| - 2*K*|x|^2 ≤ C x)
    (hn : ∀ x y : ℝ, |x| ≤ 1/4 → |y| ≤ 1/4 → 0 ≤ (x*y+b)^2+C x-b^2+ε)
    (x : ℝ) (hx : |x| ≤ 1/4) : 0 ≤ C x-b^2+ε := by
  by_cases h : |x| ≤ 4*|b|
  · have hK' : 0 ≤ K := by linarith
    have hab := le_mul_of_one_le_left (abs_nonneg b) hK
    have hax := le_mul_of_one_le_left (abs_nonneg x) hK
    have h₁ : 16*K*|x| ≤ t := by nlinarith only [hb,mul_le_mul_of_nonneg_left h hK']
    have h₂ : |x| ≤ t := by linarith only [h₁,hax,abs_nonneg x]
    have h₃ : |b| ≤ t/8 := by linarith only [hb,hab,abs_nonneg b]
    have h₄ := pow_le_pow_left₀ (abs_nonneg b) h₃ 2
    rw [sq_abs] at h₄
    nlinarith only [htay x hx,hε,h₄,mul_le_mul_of_nonneg_right h₁ ht.le,
      mul_le_mul_of_nonneg_right h₁ (abs_nonneg x),mul_le_mul_of_nonneg_left h₂ ht.le,
      sq_nonneg t]
  · have hpos : 0 < |x| := (by positivity : 0 ≤ 4*|b|).trans_lt (lt_of_not_ge h)
    have hy : |-b/x| ≤ 1/4 := by
      rw [abs_div,abs_neg,div_le_iff₀ hpos]
      linarith only [lt_of_not_ge h]
    have hh := hn x (-b/x) hx hy
    simpa [show x*(-b/x)+b = 0 by field_simp [abs_pos.mp hpos]; ring] using hh

/-- On the terminal real rectangle a near-nonnegative pencil has three real
analytic square factors after adding the same scalar error. -/
theorem vertex_terminal_squares (C : BidiskWiener) {t b K ε : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hK : 1 ≤ K) (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hb : 64*K*|b| ≤ t)
    (hC : ‖C‖ ≤ K) (hm : C (0,0) = t^2) (hl : |C (1,0)| ≤ K*t)
    (hn : ∀ x y : ℝ, |x| ≤ 1/4 → |y| ≤ 1/4 →
      0 ≤ (x*y+b)^2+(wienerEval C (x,0)).re-b^2+ε) :
    LocalSquareFactors (fun z : Fin 2 → ℂ ↦ (z 0*z 1+(b : ℂ))^2 +
      wienerEval C (z 0,0)-(b : ℂ)^2) (1/8) ε (K+4) 3 := by
  let G (z : ℂ) := wienerEval C (z,0)-(b : ℂ)^2+(ε : ℂ)
  have hK' : 0 ≤ K := by linarith
  have hb₁ : |b| ≤ 1 := by
    linarith only [hb,ht',le_mul_of_one_le_left (abs_nonneg b) hK,abs_nonneg b]
  have htay (x : ℝ) (hx : |x| ≤ 1/4) :
      t^2 - K*t*|x| - 2*K*|x|^2 ≤ (wienerEval C (x,0)).re := by
    have hz : ‖(x : ℂ)‖ ≤ 1/2 := by simpa using hx.trans (by norm_num : (1/4 : ℝ) ≤ 1/2)
    have h := (stationary_horizontal_taylor C 0 (ρ := 1) zero_le_one le_rfl).2 (x : ℂ) hz
    have H (z : ℂ × ℂ) : wienerEval 0 z = 0 := by simp [wienerEval]
    simp only [one_mul,ofReal_one,lp.coeFn_zero,Pi.zero_apply,add_zero,H,mul_zero,
      norm_zero,Complex.norm_real,Real.norm_eq_abs] at h
    have h' := (abs_le.mp ((abs_re_le_norm _).trans h)).1
    simp [hm,← ofReal_pow] at h'
    rw [sq_abs] at h ⊢
    have hlin := (abs_mul (C (1,0)) x).le.trans (mul_le_mul_of_nonneg_right hl (abs_nonneg x))
    nlinarith only [h',(neg_abs_le (C (1,0)*x)),hlin,mul_le_mul_of_nonneg_right hC (sq_nonneg x)]
  have ha : AnalyticOnNhd ℂ G (closedBall 0 (1/4)) := by
    intro z hz
    have hzz : (z,0) ∈ ball (0 : ℂ × ℂ) 1 := by
      apply mem_ball_zero_iff.mpr
      exact max_lt ((mem_closedBall_zero_iff.mp hz).trans_lt (by norm_num)) (by simp)
    exact (((wienerEval_analytic C _ hzz).comp (f := fun z : ℂ ↦ (z,0)) (by fun_prop)).sub
      analyticAt_const).add analyticAt_const
  have hnon : NonnegativeDiameter G (1/4) := by
    intro x hx
    have hx' : |x| ≤ 1/4 := by simpa using (mem_ball_zero_iff.mp hx).le
    obtain ⟨v,hv⟩ := wienerEval_real C x 0
    have h := vertex_terminal_floor ht hK hε hb htay hn x hx'
    simp only [ofReal_zero] at hv
    simpa [G,hv,← ofReal_pow,← ofReal_sub,← ofReal_add] using
      (show 0 ≤ v-b^2+ε by simpa [hv] using h)
  have hbound (z : ℂ) (hz : z ∈ closedBall 0 (1/4)) : ‖G z‖ ≤ K+4 := by
    have hw := (wienerEval_norm C (z := (z,0))
      (max_le ((mem_closedBall_zero_iff.mp hz).trans (by norm_num)) (by simp))).trans hC
    have hb' := pow_le_one₀ (abs_nonneg _) hb₁ (n := 2)
    calc
      _ ≤ ‖wienerEval C (z,0)‖+‖(b : ℂ)^2‖+‖(ε : ℂ)‖ := by
        dsimp [G]; grw [norm_add_le,norm_sub_le]
      _ ≤ _ := by
        rw [norm_pow,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_of_nonneg hε]
        linarith only [hw,hb',hε']
  obtain ⟨p,q,hp,hq,hpq,hreal⟩ := analytic_disk_two_squares (by norm_num) ha hnon hbound
  let u : Fin 3 → (Fin 2 → ℂ) → ℂ := ![fun z ↦ z 0*z 1+(b : ℂ),fun z ↦ p (z 0),fun z ↦ q (z 0)]
  have hz₀ (z : Fin 2 → ℂ) (hz : ‖z‖ ≤ 1/8) : z 0 ∈ ball 0 (1/4) :=
    mem_ball_zero_iff.mpr (((norm_le_pi_norm z 0).trans hz).trans_lt (by norm_num))
  have proj (z : Fin 2 → ℂ) (i : Fin 2) : AnalyticAt ℂ (fun w : Fin 2 → ℂ ↦ w i) z :=
    (ContinuousLinearMap.proj i : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z
  refine ⟨u,?_,?_⟩
  · intro i z hz
    fin_cases i
    · refine ⟨((proj z 0).mul (proj z 1)).add analyticAt_const,?_⟩
      change ‖z 0*z 1+(b : ℂ)‖^2 ≤ _
      have hh := (norm_add_le .. : ‖z 0*z 1+(b : ℂ)‖ ≤ _)
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs] at hh
      have hh' := mul_le_mul ((norm_le_pi_norm z 0).trans hz) ((norm_le_pi_norm z 1).trans hz)
        (norm_nonneg _) (by norm_num)
      have h₂ : ‖z 0*z 1+(b : ℂ)‖ ≤ 2 := by linarith only [hh,hh',hb₁]
      nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h₂ 2,hK]
    · exact ⟨(hp _ (hz₀ z hz)).comp (f := fun w : Fin 2 → ℂ ↦ w 0) (proj z 0),
        (hpq _ (hz₀ z hz)).1⟩
    · exact ⟨(hq _ (hz₀ z hz)).comp (f := fun w : Fin 2 → ℂ ↦ w 0) (proj z 0),
        (hpq _ (hz₀ z hz)).2⟩
  · intro x hx
    obtain ⟨hp',hq',he⟩ := hreal (x 0) (hz₀ (realSlice x) ((norm_realSlice_le x).trans hx))
    refine ⟨fun i ↦ ?_,?_⟩
    · fin_cases i <;> simp [u,realSlice,hp',hq']
    · simp [u,Fin.sum_univ_three,realSlice,G] at he ⊢
      linear_combination -he

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
