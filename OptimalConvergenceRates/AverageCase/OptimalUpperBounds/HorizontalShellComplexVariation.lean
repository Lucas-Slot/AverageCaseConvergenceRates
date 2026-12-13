import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealToComplexError
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SmallValueGradient

/-! # The transverse variation on a complex cluster disk -/

noncomputable section

open Set Metric
open scoped ComplexOrder

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private theorem packet_affine_remainder {g : ℂ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hg : AnalyticOnNhd ℂ g (closedBall 0 2)) (hb : ∀ z ∈ closedBall 0 2, ‖g z‖ ≤ M)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖g z - (g 0 + deriv g 0 * z)‖ ≤ M*‖z‖^2 := by
  obtain ⟨p,hp⟩ := hg 0 (mem_closedBall_self (by norm_num))
  have H := complexLineTaylor_remainder hp (R := 2) (by norm_num) hg.differentiableOn hb 1
    (by simpa using hz)
  have he : (complexLineTaylor p 1).eval z = g 0 + deriv g 0 * z := by
    simp only [complexLineTaylor,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
      Polynomial.eval_add,Polynomial.eval_monomial,pow_zero,pow_one,mul_one]
    rw [hp.deriv]
    change p 0 (fun _ ↦ 1) + p 1 (fun _ ↦ 1) * z = _
    rw [hp.coeff_zero]
  rw [he] at H
  push_cast at H
  have hh : 0 ≤ M * ‖z‖^2 := by positivity
  nlinarith only [H,hh]


/-- For a function bounded and holomorphic on the fixed bidisk, the real-axis
fourth-order value bounds at two horizontal sample points control its variation on
the entire complex cluster disk. This applies without any reality assumption at the
complex points and is uniform in the transverse width and the cluster diameter. -/
theorem horizontal_cluster_complex_variation {F : ℂ × ℂ → ℂ} {A M δ L J : ℝ}
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hL : 0 ≤ L)
    (hLδ : L*δ ≤ 1) (hJ : J ≤ 1)
    (hf : AnalyticOnNhd ℂ F (closedBall 0 2)) (hb : ∀ z ∈ closedBall 0 2, ‖F z‖ ≤ M)
    (hn : ∀ x : ℝ, x = 0 ∨ x = δ → NonnegativeDiameter (fun y ↦ F (x,y)) 1)
    (hsmall : ∀ x : ℝ, x = 0 ∨ x = δ → ‖F (x,0)‖ ≤ A*δ^4) :
    let K := 4*A+2*M
    ∀ x y : ℂ, ‖x‖ ≤ L*δ → ‖y‖ ≤ J →
      ‖F (x,y)-F (x,0)‖ ≤ (K + (2*K+M)*L + M*L^2)*δ^2*J + M*J^2 := by
  intro K
  let g (x : ℂ) := fderiv ℂ F (x,0) (0,1)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have slice {x : ℂ} (hx : ‖x‖ ≤ 2) : AnalyticOnNhd ℂ (fun y ↦ F (x,y)) (closedBall 0 2) := by
    intro y hy
    exact (hf (x,y) (mem_closedBall_zero_iff.mpr (max_le hx (mem_closedBall_zero_iff.mp hy)))).comp
      (f := fun t : ℂ ↦ (x,t)) (by fun_prop)
  have bound {x : ℂ} (hx : ‖x‖ ≤ 2) (y : ℂ) (hy : y ∈ closedBall (0:ℂ) 2) : ‖F (x,y)‖ ≤ M :=
    hb _ (mem_closedBall_zero_iff.mpr (max_le hx (mem_closedBall_zero_iff.mp hy)))
  have dz {x : ℂ} (hx : ‖x‖ ≤ 2) : deriv (fun y ↦ F (x,y)) 0 = g x := by
    have H := hf (x,0) (mem_closedBall_zero_iff.mpr (max_le hx (by simp)))
    exact (H.differentiableAt.hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_const (0:ℂ) x).prodMk (hasDerivAt_id (0:ℂ)))).deriv
  have hg : AnalyticOnNhd ℂ g (closedBall 0 2) := by
    intro x hx
    have H := (hf (x,0) (mem_closedBall_zero_iff.mpr (max_le (mem_closedBall_zero_iff.mp hx) (by simp)))).fderiv
    let T := ContinuousLinearMap.apply ℂ ℂ ((0,1) : ℂ × ℂ)
    exact (T.analyticAt _).comp (H.comp (f := fun w : ℂ ↦ (w,0)) (by fun_prop))
  have hgb (x : ℂ) (hx : x ∈ closedBall (0:ℂ) 2) : ‖g x‖ ≤ M := by
    have hx' := mem_closedBall_zero_iff.mp hx
    rw [← dz hx']
    obtain ⟨p,hp⟩ := slice hx' 0 (mem_closedBall_self (by norm_num))
    have H := (directional_taylor_control hp (R := 2) (by norm_num) (slice hx').differentiableOn
      (bound hx') (1:ℂ)).1 1
    rw [hp.deriv]
    norm_num at H
    change ‖p.coeff 1‖ ≤ M
    linarith
  have hs (x : ℝ) (hx : x = 0 ∨ x = δ) : ‖g x‖ ≤ K*δ^2 := by
    have hx' : ‖(x:ℂ)‖ ≤ 2 := by
      rcases hx with rfl | rfl <;> simp [Real.norm_of_nonneg hδ.le] <;> linarith
    rw [← dz hx']
    have hsub : ball (0:ℂ) 1 ⊆ closedBall 0 2 := ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by norm_num))
    have H := small_value_gradient (t := δ^2/4) (by positivity)
      (by linarith [pow_le_one₀ hδ.le hδ₁ (n:=2)]) ((slice hx').mono hsub) (hn x hx)
      (fun z hz ↦ bound hx' _ (hsub hz))
    have Hv := (Complex.re_le_norm _).trans (hsmall x hx)
    have Hq : (F (x,0)).re/(δ^2/4) ≤ 4*A*δ^2 := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith only [Hv]
    dsimp only [K]
    linarith
  have h0 : ‖g 0‖ ≤ K*δ^2 := by simpa using hs 0 (Or.inl rfl)
  have h1 := hs δ (Or.inr rfl)
  have hδn : ‖(δ:ℂ)‖ = δ := by simp [Real.norm_of_nonneg hδ.le]
  have hD : ‖deriv g 0‖ ≤ (2*K+M)*δ := by
    have H := packet_affine_remainder (z := (δ:ℂ)) hM hg hgb (by simpa only [hδn] using hδ₁)
    rw [hδn] at H
    have H' := norm_sub_le (g (δ:ℂ)) (g 0)
    have H'' := norm_sub_le (g (δ:ℂ)-g 0) (g (δ:ℂ)-(g 0+deriv g 0*(δ:ℂ)))
    rw [show (g (δ:ℂ)-g 0)-(g (δ:ℂ)-(g 0+deriv g 0*(δ:ℂ))) = deriv g 0*(δ:ℂ) by ring,
      norm_mul,hδn] at H''
    apply le_of_mul_le_mul_right (a := δ) _ hδ
    nlinarith only [H,H',H'',h0,h1]
  intro x y hx hy
  have hx' := hx.trans hLδ
  have hxs : ‖x‖ ≤ 2 := by linarith
  have hJ₀ := (norm_nonneg y).trans hy
  have HH := packet_affine_remainder hM hg hgb hx'
  have hgx : ‖g x‖ ≤ (K + (2*K+M)*L+M*L^2)*δ^2 := by
    have H := norm_sub_le_norm_sub_add_norm_sub (g x) (g 0+deriv g 0*x) 0
    simp only [sub_zero] at H
    have H' := norm_add_le (g 0) (deriv g 0*x)
    rw [norm_mul] at H'
    have hxd := mul_le_mul hD hx (norm_nonneg _) (by positivity)
    have hxx := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) hM
    nlinarith only [H,H',h0,HH,hxd,hxx]
  have H := packet_affine_remainder hM (slice hxs) (bound hxs) (hy.trans hJ)
  rw [dz hxs] at H
  have H' := norm_sub_le_norm_sub_add_norm_sub (F (x,y)) (F (x,0)+g x*y) (F (x,0))
  rw [add_sub_cancel_left, norm_mul] at H'
  have hxy := mul_le_mul hgx hy (norm_nonneg _) (by positivity)
  have hyy := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy 2) hM
  linarith


/-- Four nearby horizontal roots give the two small real values used in the complex
variation estimate. No horizontal or transverse jet assumption is required. -/
theorem horizontal_four_root_complex_variation {F : ℂ × ℂ → ℂ} {u : ℂ → ℂ} {r : Fin 4 → ℂ}
    {U M δ L J : ℝ} (hU : 0 ≤ U) (hM : 0 ≤ M) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hL : 0 ≤ L)
    (hLδ : L*δ ≤ 1) (hJ : J ≤ 1)
    (hf : AnalyticOnNhd ℂ F (closedBall 0 2)) (hb : ∀ z ∈ closedBall 0 2, ‖F z‖ ≤ M)
    (hn : ∀ x : ℝ, x = 0 ∨ x = δ → NonnegativeDiameter (fun y ↦ F (x,y)) 1)
    (hr : ∀ i, ‖r i‖ ≤ δ)
    (hfac : ∀ x : ℝ, x = 0 ∨ x = δ → ‖u x‖ ≤ U ∧ F (x,0) = u x * ∏ i, ((x:ℂ)-r i)) :
    let K := 64*U+2*M
    ∀ x y : ℂ, ‖x‖ ≤ L*δ → ‖y‖ ≤ J →
      ‖F (x,y)-F (x,0)‖ ≤ (K + (2*K+M)*L + M*L^2)*δ^2*J + M*J^2 := by
  have H (x : ℝ) (hx : x = 0 ∨ x = δ) : ‖F (x,0)‖ ≤ (16*U)*δ^4 := by
    obtain ⟨hu,he⟩ := hfac x hx
    have hlen : ‖(x:ℂ)‖ ≤ δ := by
      rcases hx with rfl | rfl <;> simp [Real.norm_of_nonneg hδ.le,hδ.le]
    have hprod : (∏ i, ‖(x:ℂ)-r i‖) ≤ (2*δ)^4 := by
      simpa using Finset.prod_le_prod₀ (s:=Finset.univ) (fun i _ ↦ norm_nonneg ((x:ℂ)-r i))
        (fun i _ ↦ show ‖(x:ℂ)-r i‖ ≤ 2*δ by linarith [norm_sub_le (x:ℂ) (r i),hr i])
    rw [he,norm_mul,norm_prod]
    exact (mul_le_mul hu hprod (Finset.prod_nonneg (fun i _ ↦ norm_nonneg _)) hU).trans_eq (by ring)
  simpa only [show 4*(16*U)+2*M = 64*U+2*M by ring] using
    horizontal_cluster_complex_variation (by positivity : 0 ≤ 16*U) hM hδ hδ₁ hL hLδ hJ hf hb hn H

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
