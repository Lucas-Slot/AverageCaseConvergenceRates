import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.GrowthCertificates

/-! Exact quartic-plus-unit certificate for a remote or boundary minimizer. -/

noncomputable section

open Set Metric Complex MvPolynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem distant_growth_certificate {f : (Fin 2 → ℂ) → ℂ} {p : MvPolynomial (Fin 2) ℝ}
    (hp : p.totalDegree ≤ 4) {κ ε L T M N : ℝ} (hκ : 0 < κ) (hε : 0 ≤ ε) (hL : 1 ≤ L)
    (hT : 0 ≤ T) (hN : 0 ≤ N) (hg : ∀ x, -(ε*(1+squaredDistance 0 x)^2) ≤ eval x p)
    (hi : ∀ x, squaredDistance 0 x ≤ L → κ ≤ eval x p)
    (hpoly : ∀ x : Fin 2 → ℝ, ‖x‖ ≤ 2*T → eval x (distantGrowthQuartic p 0 κ ε L) ≤ N^2)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 T)) (hr : ∀ x : Fin 2 → ℝ, ‖x‖ ≤ T → (f (realSlice x)).im=0)
    (herr : ∀ z ∈ closedBall 0 T, ‖f z-complexPolynomialValue p z‖ ≤ M)
    (hs : M+(4*ε+κ/L^2)*(2*T^2)^2 ≤ κ/2) :
    ∃ m ≤ 7, LocalSquareFactors f T 0 (max ((9*N)^2) (2*κ)) m := by
  let S := distantGrowthQuartic p 0 κ ε L
  let b := 4*ε+κ/L^2
  have hb : 0 ≤ b := by dsimp [b]; positivity
  let g (z : Fin 2 → ℂ) := f z - complexPolynomialValue S z
  let u (z : Fin 2 → ℂ) := z 0^2+z 1^2
  have he (z) : g z-(κ:ℂ)=f z-complexPolynomialValue p z-(b:ℂ)*(u z)^2 := by
    simp [g,S,b,u,complexPolynomialValue,distantGrowthQuartic,squaredDistancePolynomial]
    ring
  have hnear (z) (hz : z ∈ closedBall 0 T) : ‖g z-(κ:ℂ)‖ ≤ κ/2 := by
    have hu : ‖u z‖ ≤ 2*T^2 := by
      apply (norm_add_le ..).trans
      simp only [norm_pow]
      linarith [pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm z 0).trans (mem_closedBall_zero_iff.mp hz)) 2,
        pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm z 1).trans (mem_closedBall_zero_iff.mp hz)) 2]
    rw [he]
    apply (norm_sub_le ..).trans
    simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hb]
    exact (add_le_add (herr _ hz) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2) hb)).trans hs
  obtain ⟨m,hm,H⟩ := quartic_polynomial_factors (growthQuartic_degrees hp 0 κ ε L).2
    (distantGrowthQuartic_nonneg hκ.le hε hL hg hi) hT hN hpoly
  obtain ⟨v,hv,heq,hn,hreal⟩ := analytic_sqrt_unit (f := g)
    (fun z hz ↦ (hf z hz).sub (analytic_complexPolynomialValue S z)) (fun z hz ↦ by
      have hh := (abs_le.mp ((abs_re_le_norm _).trans (hnear z hz))).1
      rw [Complex.sub_re,Complex.ofReal_re] at hh
      linarith)
  have G : LocalSquareFactors g T 0 (2*κ) 1 := by
    refine ⟨fun _ ↦ v,fun _ z hz ↦ ⟨hv _ (mem_closedBall_zero_iff.mpr hz),?_⟩,?_⟩
    · have hzz := mem_closedBall_zero_iff.mpr hz
      rw [hn _ hzz]
      have h := norm_add_le (g z-(κ:ℂ)) (κ:ℂ)
      rw [sub_add_cancel,Complex.norm_real,Real.norm_of_nonneg hκ.le] at h
      linarith [hnear z hzz]
    · intro x hx
      have hz := mem_closedBall_zero_iff.mpr ((norm_realSlice_le x).trans hx)
      refine ⟨fun _ ↦ hreal _ hz ?_,?_⟩
      · simp [g,complexPolynomialValue_real,hr x hx,Complex.sub_im]
      · simp [heq _ hz]
  refine ⟨m+1,by omega,H.combine G ?_⟩
  intro x _
  change f (realSlice x)=complexPolynomialValue S (realSlice x)+(f (realSlice x)-complexPolynomialValue S (realSlice x))
  abel

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
