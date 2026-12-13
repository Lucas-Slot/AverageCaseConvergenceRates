import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalCurvatureInterval
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalShellPreparedVariation

/-! A fourth-order bound for the prepared quartic on the bidisk at the
horizontal cluster and vertical curvature scale. Summing four real reflections
cancels the odd and mixed Taylor terms. -/

noncomputable section

open Set Metric
open scoped ComplexOrder

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def horizontalTranslatedMonic (a : ℂ → Fin 4 → ℂ) (c : ℝ) (z : ℂ × ℂ) :=
  horizontalMonicValue (a z.2) ((c:ℂ)+z.1)

theorem horizontalTranslatedMonic_analytic {a : ℂ → Fin 4 → ℂ} (ha : AnalyticOnNhd ℂ a (ball 0 1)) (c : ℝ) :
    AnalyticOnNhd ℂ (horizontalTranslatedMonic a c) (closedBall 0 (1/2)) := by
  intro z hz
  have hzy := (le_max_right .. : ‖z.2‖ ≤ ‖z‖).trans (mem_closedBall_zero_iff.mp hz)
  have hy : z.2 ∈ ball (0:ℂ) 1 := mem_ball_zero_iff.mpr (by linarith only [hzy])
  have h (i : Fin 4) : AnalyticAt ℂ (fun w : ℂ × ℂ ↦ a w.2 i) z :=
    (analyticAt_pi_iff.mp (ha _ hy) i).comp ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt z)
  have X : AnalyticAt ℂ (fun w : ℂ × ℂ ↦ (c:ℂ)+w.1) z :=
    analyticAt_const.add ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt z)
  exact (((((X.pow 4).add (h 0)).add ((h 1).mul X)).add ((h 2).mul (X.pow 2)))).add
    ((h 3).mul (X.pow 3))

theorem horizontalTranslatedMonic_bound {a : ℂ → Fin 4 → ℂ} {c : ℝ} (hc : |c| ≤ 1/2)
    (hB : ∀ y : ℂ, ‖y‖ ≤ 1 → ∀ i, ‖a y i‖ ≤ 1) (z : ℂ × ℂ) (hz : z ∈ closedBall 0 (1/2)) :
    ‖horizontalTranslatedMonic a c z‖ ≤ 121 := by
  have hx := (le_max_left .. : ‖z.1‖ ≤ ‖z‖).trans (mem_closedBall_zero_iff.mp hz)
  have hy := (le_max_right .. : ‖z.2‖ ≤ ‖z‖).trans (mem_closedBall_zero_iff.mp hz)
  apply horizontal_monic_outer_bound _ (hB _ (by linarith only [hy]))
  have h := norm_add_le (c:ℂ) z.1
  rw [Complex.norm_real,Real.norm_eq_abs] at h
  linarith only [h,hx,hc]

private def horizontalQuadraticAt (a : Fin 4 → ℂ) (c : ℝ) := 6*(c:ℂ)^2+3*a 3*c+a 2

private theorem horizontal_pair_real (a : Fin 4 → ℂ) (c x : ℝ) :
    (horizontalMonicValue a ((c:ℂ)+x)).re+(horizontalMonicValue a ((c:ℂ)-x)).re =
      2*(horizontalMonicValue a c).re+2*(horizontalQuadraticAt a c).re*x^2+2*x^4 := by
  have he : horizontalMonicValue a ((c:ℂ)+x)+horizontalMonicValue a ((c:ℂ)-x) =
      2*horizontalMonicValue a c+2*horizontalQuadraticAt a c*(x:ℂ)^2+2*(x:ℂ)^4 := by
    dsimp only [horizontalMonicValue,horizontalQuadraticAt]; ring
  have h₁ (z : ℂ) : (2*z).re=2*z.re := by simp only [two_mul,Complex.add_re]
  have h₂ (z : ℂ) : (2*z*(x:ℂ)^2).re=2*z.re*x^2 := by simp [pow_two,Complex.mul_re,Complex.mul_im]
  have h₄ : (2*(x:ℂ)^4).re=2*x^4 := by rw [← Complex.ofReal_pow,h₁,Complex.ofReal_re]
  have h := congrArg Complex.re he
  simp only [Complex.add_re] at h
  rw [h₂,h₄,h₁] at h
  exact h

private theorem horizontal_curvature_scale_real {a : ℂ → Fin 4 → ℂ} {c D s : ℝ}
    (ha : AnalyticOnNhd ℂ a (ball 0 1)) (hB : ∀ y : ℂ, ‖y‖ ≤ 1 → ∀ i, ‖a y i‖ ≤ 1)
    (hn : ∀ x y : ℝ, |x| ≤ 3/4 → |y| ≤ 1/2 → 0 ≤ horizontalMonicValue (a y) x)
    (hc : |c| ≤ 1/2) (hs : 0 < s) (hs₁ : s ≤ 1/4) (hD : D ≤ s) {r : Fin 4 → ℂ}
    (hr : ∀ i, dist (c:ℂ) (r i) ≤ D) (he : ∀ z, horizontalMonicValue (a 0) z = ∏ i, (z-r i))
    {p : FormalMultilinearSeries ℂ ℂ ℂ} (hp : HasFPowerSeriesAt (fun y ↦ horizontalMonicValue (a y) c) p 0)
    (hcurv : (p.coeff 2).re ≤ s^2) {x y : ℝ} (hx : |x| ≤ s) (hy : |y| ≤ s) :
    ‖horizontalTranslatedMonic a c (x,y)‖ ≤ 20000*s^4 := by
  let f (z : ℂ) := horizontalMonicValue (a z) c
  let q (z : ℂ) := horizontalQuadraticAt (a z) c
  have hf : AnalyticOnNhd ℂ f (closedBall 0 (1/2)) := by
    intro z hz
    have H := horizontalTranslatedMonic_analytic ha c ((0:ℂ),z) (mem_closedBall_zero_iff.mpr
      (max_le (by norm_num) (mem_closedBall_zero_iff.mp hz)))
    simpa only [Function.comp_def,horizontalTranslatedMonic,add_zero,f] using
      H.comp (f := fun t : ℂ ↦ ((0:ℂ),t)) (by fun_prop)
  have hfb (z : ℂ) (hz : z ∈ closedBall 0 (1/2)) : ‖f z‖ ≤ 121 := by
    simpa only [f,horizontalTranslatedMonic,add_zero] using horizontalTranslatedMonic_bound hc hB ((0:ℂ),z)
      (mem_closedBall_zero_iff.mpr (max_le (by norm_num) (mem_closedBall_zero_iff.mp hz)))
  have hq : AnalyticOnNhd ℂ q (closedBall 0 (1/2)) := by
    intro z hz
    have hzy := mem_closedBall_zero_iff.mp hz
    have h := analyticAt_pi_iff.mp (ha z (mem_ball_zero_iff.mpr (by linarith only [hzy])))
    exact (analyticAt_const.add ((analyticAt_const.mul (h 3)).mul analyticAt_const)).add (h 2)
  have hqb (z : ℂ) (hz : z ∈ closedBall 0 (1/2)) : ‖q z‖ ≤ 10 := by
    have hzy := mem_closedBall_zero_iff.mp hz
    have H := hB z (by linarith only [hzy])
    have hc' : ‖(c:ℂ)‖ ≤ 1 := by rw [Complex.norm_real,Real.norm_eq_abs]; linarith only [hc]
    have h₁ : ‖6*(c:ℂ)^2‖ ≤ 6 := by rw [norm_mul,norm_pow,Complex.norm_ofNat]; nlinarith only [pow_le_one₀ (n:=2) (norm_nonneg _) hc']
    have h₂ : ‖3*(a z 3)*(c:ℂ)‖ ≤ 3 := by
      simp only [norm_mul,Complex.norm_ofNat]
      apply (mul_le_of_le_one_right (by positivity) hc').trans
      linarith only [H 3]
    exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) (H 2)).trans_eq (by norm_num))
  have small (v : ℝ) (hv : |v| ≤ s) : (horizontalMonicValue (a 0) ((c:ℂ)+v)).re ≤ 16*s^4 := by
    apply (Complex.re_le_norm _).trans
    rw [he,norm_prod]
    have hb (i : Fin 4) : ‖(c:ℂ)+v-r i‖ ≤ 2*s := by
      rw [show (c:ℂ)+v-r i=((c:ℂ)-r i)+v by ring]
      apply (norm_add_le _ _).trans
      rw [← dist_eq_norm,Complex.norm_real,Real.norm_eq_abs]
      linarith only [hr i,hv,hD]
    have H := Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ ↦ norm_nonneg ((c:ℂ)+v-r i)) (fun i _ ↦ hb i)
    norm_num [mul_pow] at H ⊢
    exact H
  have h0 : (f 0).re ≤ 16*s^4 := by simpa [f] using small 0 (by simpa using hs.le)
  have h0₀ := (Complex.nonneg_iff.mp (hn c 0 (by linarith only [hc]) (by norm_num))).1
  have hq₀ : (q 0).re ≤ 16*s^2 := by
    have hpair := horizontal_pair_real (a 0) c s
    have hpos := small s (abs_of_pos hs).le
    have hneg := small (-s) (by rw [abs_neg,abs_of_pos hs])
    rw [Complex.ofReal_neg,←sub_eq_add_neg] at hneg
    have hconst : 0 ≤ (horizontalMonicValue (a 0) c).re := by simpa using h0₀
    apply le_of_mul_le_mul_right (a := 2*s^2) _ (by positivity)
    dsimp only [q]
    nlinarith only [hpair,hpos,hneg,hconst,sq_nonneg (s^2)]
  have hy₂ : y^2 ≤ s^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg y) hy 2
  have hx₂ : x^2 ≤ s^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hx 2
  have hx₄ : x^4 ≤ s^4 := by nlinarith only [pow_le_pow_left₀ (sq_nonneg x) hx₂ 2]
  have hfY : (f y).re+(f (-y)).re ≤ 7778*s^4 := by
    have H := (horizontal_even_diameter hp (by norm_num : (0:ℝ)≤121) hs.le hs₁ hf hfb hy).2
    have H' := (mul_le_mul_of_nonneg_right hcurv (sq_nonneg y)).trans (mul_le_mul_of_nonneg_left hy₂ (sq_nonneg s))
    change (f y).re+(f (-y)).re ≤ _ at H
    nlinarith only [H,H',h0]
  have hqY : (q y).re+(q (-y)).re ≤ 192*s^2 := by
    obtain ⟨pq,hpq⟩ := hq 0 (mem_closedBall_self (by norm_num))
    have H := (horizontal_even_diameter hpq (by norm_num : (0:ℝ)≤10) hs.le hs₁ hq hqb hy).1
    nlinarith only [H,hq₀]
  have hsign (v w : ℝ) (hv : |v| ≤ s) (hw : |w| ≤ s) : 0 ≤ horizontalMonicValue (a w) ((c:ℂ)+v) := by
    simpa only [Complex.ofReal_add] using hn (c+v) w (by linarith only [abs_add_le c v,hc,hv,hs₁])
      (by linarith only [hw,hs₁])
  have hnegx : |-x| ≤ s := (abs_neg x).symm ▸ hx
  have hnegy : |-y| ≤ s := (abs_neg y).symm ▸ hy
  have h₁ := (Complex.nonneg_iff.mp (hsign (-x) y hnegx hy)).1
  have h₂ := (Complex.nonneg_iff.mp (hsign x (-y) hx hnegy)).1
  have h₃ := (Complex.nonneg_iff.mp (hsign (-x) (-y) hnegx hnegy)).1
  simp only [Complex.ofReal_neg,←sub_eq_add_neg] at h₁ h₂ h₃
  have hp₁ := horizontal_pair_real (a y) c x
  have hp₂ := horizontal_pair_real (a (-(y:ℂ))) c x
  have hqsum := (mul_le_mul_of_nonneg_right hqY (sq_nonneg x)).trans
    (mul_le_mul_of_nonneg_left hx₂ (by positivity))
  change ‖horizontalMonicValue (a y) ((c:ℂ)+x)‖ ≤ _
  have hnorm := congrArg Complex.re (Complex.eq_coe_norm_of_nonneg (hsign x y hx hy))
  simp only [Complex.ofReal_re] at hnorm
  rw [← hnorm]
  dsimp only [f,q] at hfY hqsum
  nlinarith only [hp₁,hp₂,hfY,hqsum,h₁,h₂,h₃,hx₄,sq_nonneg (s^2)]

/-- Nonnegativity on the real rectangle, the four roots, and one vertical
quadratic coefficient control the entire complex bidisk of radius s. -/
theorem horizontal_curvature_scale_bidisk {a : ℂ → Fin 4 → ℂ} {c D s : ℝ}
    (ha : AnalyticOnNhd ℂ a (ball 0 1)) (hB : ∀ y : ℂ, ‖y‖ ≤ 1 → ∀ i, ‖a y i‖ ≤ 1)
    (hn : ∀ x y : ℝ, |x| ≤ 3/4 → |y| ≤ 1/2 → 0 ≤ horizontalMonicValue (a y) x)
    (hc : |c| ≤ 1/2) (hs : 0 < s) (hs₁ : s ≤ 1/4) (hD : D ≤ s) {r : Fin 4 → ℂ}
    (hr : ∀ i, dist (c:ℂ) (r i) ≤ D) (he : ∀ z, horizontalMonicValue (a 0) z = ∏ i, (z-r i))
    {p : FormalMultilinearSeries ℂ ℂ ℂ} (hp : HasFPowerSeriesAt (fun y ↦ horizontalMonicValue (a y) c) p 0)
    (hcurv : (p.coeff 2).re ≤ s^2) :
    ∀ x y : ℂ, ‖x‖ ≤ s → ‖y‖ ≤ s → ‖horizontalTranslatedMonic a c (x,y)‖ ≤ 20000000*s^4 := by
  let f := horizontalTranslatedMonic a c
  have hf := horizontalTranslatedMonic_analytic ha c
  have hb := horizontalTranslatedMonic_bound hc hB
  have hreal {x y : ℝ} (hx : |x| ≤ s) (hy : |y| ≤ s) :=
    horizontal_curvature_scale_real ha hB hn hc hs hs₁ hD hr he hp hcurv hx hy
  have houter : s ≤ 1/2 := by linarith only [hs₁]
  have hfirst (y : ℝ) (hy : |y| ≤ s) (x : ℂ) (hx : ‖x‖ ≤ s) : ‖f (x,y)‖ ≤ (27*20000+896*121)*s^4 := by
    have hy' : ‖(y:ℂ)‖ ≤ 1/2 := by rw [Complex.norm_real,Real.norm_eq_abs]; exact hy.trans houter
    have hmem {z : ℂ} (hz : z ∈ closedBall 0 (1/2)) : (z,(y:ℂ)) ∈ closedBall (0 : ℂ × ℂ) (1/2) :=
      mem_closedBall_zero_iff.mpr (max_le (mem_closedBall_zero_iff.mp hz) hy')
    exact horizontal_small_real_interval (by norm_num : (0:ℝ)≤121) (by norm_num : (0:ℝ)≤20000)
      hs hs₁ (fun z hz ↦ (hf _ (hmem hz)).comp (f := fun w : ℂ ↦ (w,(y:ℂ))) (by fun_prop))
      (fun z hz ↦ hb _ (hmem hz)) (fun u hu ↦ hreal hu hy) hx
  intro x y hx hy
  have hmem {z : ℂ} (hz : z ∈ closedBall 0 (1/2)) : (x,z) ∈ closedBall (0 : ℂ × ℂ) (1/2) :=
    mem_closedBall_zero_iff.mpr (max_le (hx.trans houter) (mem_closedBall_zero_iff.mp hz))
  have hh := horizontal_small_real_interval (by norm_num : (0:ℝ)≤121)
    (by norm_num : (0:ℝ)≤27*20000+896*121) hs hs₁
    (fun z hz ↦ (hf _ (hmem hz)).comp (f := fun w : ℂ ↦ (x,w)) (by fun_prop))
    (fun z hz ↦ hb _ (hmem hz)) (fun u hu ↦ hfirst u hu x hx) hy
  exact hh.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
