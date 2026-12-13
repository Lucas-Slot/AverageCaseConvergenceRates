import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.LocalSquareFactors

/-! Restoring the physical radius and amplitude of an exact certificate
for a quartically rescaled residual. -/

noncomputable section
open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem LocalSquareFactors.rescale_quartic {n m : ℕ} {f g : (Fin n → ℂ) → ℂ} {T R B : ℝ} (hT : 0 < T)
    (H : LocalSquareFactors g R 0 B m)
    (he : ∀ x : Fin n → ℝ, ‖x‖ ≤ R → (T:ℂ)^4*g (realSlice x)=f ((T:ℂ) • realSlice x)) :
    LocalSquareFactors f (T*R) 0 (T^4*B) m := by
  obtain ⟨v,hv,hs⟩ := H
  let u (i : Fin m) (z : Fin n → ℂ) := (T:ℂ)^2*v i ((T⁻¹:ℝ) • z)
  have hn {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (z : E) (hz : ‖z‖ ≤ T*R) :
      ‖(T⁻¹:ℝ) • z‖ ≤ R := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hT.le)]
    exact (mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hT.le)).trans_eq (by field_simp)
  refine ⟨u,fun i z hz ↦ ?_,fun x hx ↦ ?_⟩
  · obtain ⟨ha,hb⟩ := hv i _ (hn z hz)
    have hc : AnalyticAt ℂ (fun w : Fin n → ℂ ↦ (T⁻¹:ℝ) • w) z := by
      exact ((((T⁻¹:ℝ):ℂ) • ContinuousLinearMap.id ℂ (Fin n → ℂ))).analyticAt z
    refine ⟨analyticAt_const.mul (ha.comp hc),?_⟩
    rw [show ‖u i z‖^2 = T^4*‖v i ((T⁻¹:ℝ) • z)‖^2 by
      simp only [u,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hT.le]; ring]
    exact mul_le_mul_of_nonneg_left hb (pow_nonneg hT.le _)
  · let y := (T⁻¹:ℝ) • x
    have hy := hn x hx
    have hy' : realSlice y = (T⁻¹:ℝ) • realSlice x := by
      ext i
      simp [realSlice,y,Complex.real_smul]
    have hxy : (T:ℂ) • realSlice y = realSlice x := by
      rw [show realSlice y=((T⁻¹:ℝ):ℂ) • realSlice x from hy',smul_smul,Complex.ofReal_inv,mul_inv_cancel₀ (by exact_mod_cast hT.ne'),one_smul]
    obtain ⟨hr,hsum⟩ := hs y hy
    simp only [Complex.ofReal_zero,add_zero] at hsum ⊢
    constructor
    · intro i
      change ((T:ℂ)^2*v i ((T⁻¹:ℝ) • realSlice x)).im=0
      rw [← hy',← Complex.ofReal_pow,Complex.mul_im,hr i]
      simp only [Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_mul,add_zero]
    · rw [← hxy,← he y hy,hsum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [u]
      rw [hxy,← hy',mul_pow]
      ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
