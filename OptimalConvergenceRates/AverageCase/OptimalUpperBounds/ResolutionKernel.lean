import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ResolutionChoice

/-! A polylogarithmic loss of radius and an exponential polylogarithmic
factor budget are admissible in the spherical localization estimate. -/

noncomputable section
open Real Filter
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem orderLog_atTop : Tendsto orderLog atTop atTop :=
  tendsto_atTop_add_const_left atTop 1 (tendsto_log_atTop.comp
    (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop))

theorem resolution_kernel {u γ C : ℝ} (hu : 0 < u) (hγ : 0 < γ) (hC : 0 ≤ C)
    (b j n : ℕ) (A : ℝ) :
    ∀ᶠ s : ℕ in atTop, ∀ δ : ℝ,
      u*resolution (b+j+2) s/(orderLog s)^b ≤ δ →
      A ≤ (s:ℝ)*δ ∧ (8*(s:ℝ))^n*exp (C*(orderLog s)^j)*exp (-γ*s*δ) ≤
        (8:ℝ)^n/((s:ℝ)+1)^32 := by
  let c := γ*u/2
  have hc : 0 < c := by dsimp [c]; positivity
  filter_upwards [eventually_gluing_error b j hc hC n,orderLog_atTop.eventually_ge_atTop (2*A/u),
    eventually_ge_atTop (1:ℕ)] with s hkernel hl hs
  intro δ hδ
  let l := orderLog s
  let x := (s:ℝ)+1
  let r := resolution (b+j+2) s
  have h₁ : 1 ≤ l := one_le_orderLog s
  have hl' : 0 < l := zero_lt_one.trans_le h₁
  have hx : 0 < x := by dsimp [x]; positivity
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hx' : x/2 ≤ (s:ℝ) := by dsimp [x]; linarith
  have hr : 0 < r := resolution_pos ..
  have hd : 0 ≤ δ := (by positivity : 0 ≤ u*r/l^b).trans hδ
  have hprod : x/2*(u*r/l^b) ≤ (s:ℝ)*δ :=
    mul_le_mul hx' hδ (by positivity) (by positivity)
  have he : x/2*(u*r/l^b) = u/2*l^(j+2) := by
    change x/2*(u*(l^(b+j+2)/x)/l^b)=_
    rw [show b+j+2=b+(j+2) by omega,pow_add]
    field_simp
  have hlj : l ≤ l^(j+2) := by
    simpa only [pow_one] using (pow_le_pow_right₀ h₁ (show 1 ≤ j+2 by omega))
  constructor
  · have H := (div_le_iff₀ hu).mp hl
    rw [he] at hprod
    nlinarith only [H,hprod,mul_le_mul_of_nonneg_left hlj hu.le]
  have hExp : exp (-γ*s*δ) ≤ exp (-c*x*r/l^b) := by
    apply exp_le_exp.mpr
    calc -γ*(s:ℝ)*δ = -γ*((s:ℝ)*δ) := by ring
         _ ≤ -γ*(x/2*(u*r/l^b)) := mul_le_mul_of_nonpos_left hprod (neg_nonpos.mpr hγ.le)
         _ = _ := by dsimp only [c]; ring
  have hsx : (s:ℝ) ≤ x := by dsimp [x]; linarith
  have H := mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hsx n) (exp_pos _).le) hExp
    (exp_pos _).le (show 0 ≤ x^n*exp (C*l^j) by positivity)
  have hone : 1 ≤ x := by dsimp [x]; linarith
  have hpow : x^(-(35:ℤ)) ≤ 1/x^32 := by
    simp only [zpow_neg,zpow_ofNat,one_div]
    exact inv_anti₀ (pow_pos hx _) (pow_le_pow_right₀ hone (by decide : 32 ≤ 35))
  calc (8*(s:ℝ))^n*exp (C*l^j)*exp (-γ*s*δ) =
      (8:ℝ)^n*((s:ℝ)^n*exp (C*l^j)*exp (-γ*s*δ)) := by rw [mul_pow]; ring
       _ ≤ (8:ℝ)^n*(1/x^32) := mul_le_mul_of_nonneg_left (H.trans (hkernel.trans hpow)) (by positivity)
       _ = _ := by ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
