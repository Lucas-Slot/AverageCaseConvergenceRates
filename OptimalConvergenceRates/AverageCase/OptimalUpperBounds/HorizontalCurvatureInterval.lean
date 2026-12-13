import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealToComplexError

/-! Even Taylor estimates on a real diameter and propagation of a fourth-order
smallness bound from that diameter to a complex disk. -/

noncomputable section

open Set Metric Complex Polynomial

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem horizontal_scaled_polynomial_bound {P : ℂ[X]} {n : ℕ} (hP : P.natDegree ≤ n)
    {s M : ℝ} (hs : 0 < s) (hM : 0 ≤ M) (hreal : ∀ t : ℝ, |t| ≤ s → ‖P.eval (t:ℂ)‖ ≤ M)
    {z : ℂ} (hz : ‖z‖ ≤ s) : ‖P.eval z‖ ≤ M*3^n := by
  let Q := P.comp (C (s:ℂ)*X)
  have hc : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hdeg : Q.natDegree ≤ n := by
    exact (natDegree_comp_le ..).trans (by simpa [natDegree_C_mul_X (s:ℂ) hc] using hP)
  have hq (t : ℝ) (ht : |t| ≤ 1) : ‖Q.eval (t:ℂ)‖ ≤ M := by
    have hh := hreal (s*t) (by rw [abs_mul,abs_of_pos hs]; exact mul_le_of_le_one_right hs.le ht)
    simpa [Q,eval_comp] using hh
  have hn : ‖z/(s:ℂ)‖ ≤ 1 := by rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hs.le]; exact (div_le_one hs).mpr hz
  have h := scalar_interval_growth hdeg hq (z/(s:ℂ))
  have he : Q.eval (z/(s:ℂ)) = P.eval z := by
    simp only [Q,eval_comp,eval_mul,eval_C,eval_X]
    congr 1
    field_simp
  rw [he] at h
  exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith only [hn]) n) hM)

private theorem half_disk_remainder {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {M s : ℝ} (hM : 0 ≤ M) (hs : 0 ≤ s) (hs₁ : s ≤ 1/4)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 (1/2))) (hb : ∀ z ∈ closedBall 0 (1/2), ‖f z‖ ≤ M)
    (k : ℕ) {z : ℂ} (hz : ‖z‖ ≤ s) :
    ‖f z - (complexLineTaylor p k).eval z‖ ≤ 2*M*(2*s)^(k+1) := by
  apply (complexLineTaylor_remainder hp (R := 1/2) (by norm_num) hf.differentiableOn hb k
    (by norm_num; linarith only [hz,hs₁])).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  norm_num
  linarith only [hz]

theorem horizontal_even_diameter {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {M s : ℝ} (hM : 0 ≤ M) (hs : 0 ≤ s) (hs₁ : s ≤ 1/4)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 (1/2))) (hb : ∀ z ∈ closedBall 0 (1/2), ‖f z‖ ≤ M)
    {x : ℝ} (hx : |x| ≤ s) :
    (f x).re+(f (-x)).re ≤ 2*(f 0).re+16*M*s^2 ∧
    (f x).re+(f (-x)).re ≤ 2*(f 0).re+2*(p.coeff 2).re*x^2+64*M*s^4 := by
  have h₀ : p.coeff 0 = f 0 := by change p 0 (fun _ ↦ 1) = _; rw [hp.coeff_zero]
  have hrem (k : ℕ) (u : ℝ) (hu : |u| ≤ s) :
      (f u).re - ((complexLineTaylor p k).eval (u:ℂ)).re ≤ 2*M*(2*s)^(k+1) := by
    apply (Complex.re_le_norm (f u-(complexLineTaylor p k).eval (u:ℂ))).trans
    exact half_disk_remainder hp hM hs hs₁ hf hb k (by simpa only [Complex.norm_real,Real.norm_eq_abs] using hu)
  have hn : |-x| ≤ s := (abs_neg x).symm ▸ hx
  have H (k : ℕ) := add_le_add (hrem k x hx) (hrem k (-x) hn)
  have h₁ : (complexLineTaylor p 1).eval (x:ℂ)+(complexLineTaylor p 1).eval (-(x:ℂ)) = 2*f 0 := by
    simp [complexLineTaylor,Finset.sum_range_succ,h₀]; ring
  have h₃ : (complexLineTaylor p 3).eval (x:ℂ)+(complexLineTaylor p 3).eval (-(x:ℂ)) =
      2*f 0 + 2*(p.coeff 2)*(x:ℂ)^2 := by
    simp [complexLineTaylor,Finset.sum_range_succ,h₀]; ring
  have h₁' := congrArg Complex.re h₁
  have h₃' := congrArg Complex.re h₃
  have h₂re : (2*(p.coeff 2)*(x:ℂ)^2).re = 2*(p.coeff 2).re*x^2 := by
    simp [pow_two,Complex.mul_re,Complex.mul_im]
  have hfirst : (2*f 0).re = 2*(f 0).re := by simp only [two_mul,Complex.add_re]
  simp only [Complex.add_re,h₂re,hfirst] at h₁' h₃'
  have Ha := H 1
  have Hb := H 3
  push_cast at Ha Hb
  constructor <;> nlinarith only [Ha,Hb,h₁',h₃']

theorem horizontal_small_real_interval {f : ℂ → ℂ} {M A s : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hs : 0 < s) (hs₁ : s ≤ 1/4) (hf : AnalyticOnNhd ℂ f (closedBall 0 (1/2)))
    (hb : ∀ z ∈ closedBall 0 (1/2), ‖f z‖ ≤ M) (hsmall : ∀ x : ℝ, |x| ≤ s → ‖f x‖ ≤ A*s^4)
    {z : ℂ} (hz : ‖z‖ ≤ s) : ‖f z‖ ≤ (27*A+896*M)*s^4 := by
  obtain ⟨p,hp⟩ := hf 0 (mem_closedBall_self (by norm_num))
  let P := complexLineTaylor p 3
  have herr {x : ℂ} (hx : ‖x‖ ≤ s) : ‖f x - P.eval x‖ ≤ 32*M*s^4 :=
    (half_disk_remainder hp hM hs.le hs₁ hf hb 3 hx).trans_eq (by ring)
  have hreal (x : ℝ) (hx : |x| ≤ s) : ‖P.eval (x:ℂ)‖ ≤ (A+32*M)*s^4 := by
    have h := norm_sub_le_norm_sub_add_norm_sub (P.eval (x:ℂ)) (f x) 0
    simp only [sub_zero] at h
    rw [norm_sub_rev (P.eval (x:ℂ)) (f x)] at h
    linarith only [h,hsmall x hx,herr (by simpa only [Complex.norm_real,Real.norm_eq_abs] using hx : ‖(x:ℂ)‖ ≤ s)]
  have hcomplex := horizontal_scaled_polynomial_bound (complexLineTaylor_degree p 3) hs (by positivity) hreal hz
  have h := norm_sub_le_norm_sub_add_norm_sub (f z) (P.eval z) 0
  simp only [sub_zero] at h
  linarith only [h,herr hz,hcomplex]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
