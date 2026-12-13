import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.QuarticRescaling

/-! Local square vectors under independent changes of length and
amplitude. The height is rescaled by the same factor as the objective. -/

noncomputable section
open Set Metric Complex Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem LocalSquareFactors.rescale_amplitude {n m : ℕ} {f g : (Fin n → ℂ) → ℂ} {a b R B H : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (h : LocalSquareFactors g R H B m)
    (he : ∀ x : Fin n → ℝ, ‖x‖ ≤ R → (b : ℂ)*g (realSlice x) = f (realSlice (a • x))) :
    LocalSquareFactors f (a*R) (b*H) (b*B) m := by
  obtain ⟨v,hv,hs⟩ := h
  let c := Real.sqrt b
  let L : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) := ((a⁻¹ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ _
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hc₂ : c^2 = b := Real.sq_sqrt hb
  have hc₂' : (c : ℂ)^2 = (b : ℂ) := by exact_mod_cast hc₂
  have hinv (x : Fin n → ℝ) : L (realSlice x) = realSlice (a⁻¹ • x) := by
    ext1 i
    simp [L,realSlice,smul_eq_mul]
  have hnorm (z : Fin n → ℂ) (hz : ‖z‖ ≤ a*R) : ‖L z‖ ≤ R := by
    change ‖((a⁻¹ : ℝ) : ℂ) • z‖ ≤ R
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
    exact (mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr ha.le)).trans_eq (by field_simp)
  refine ⟨fun i z ↦ (c : ℂ)*v i (L z),fun i z hz ↦ ?_,fun x hx ↦ ?_⟩
  · have H' := hv i _ (hnorm z hz)
    refine ⟨analyticAt_const.mul (H'.1.comp (L.analyticAt _)),?_⟩
    rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg hc,hc₂]
    exact mul_le_mul_of_nonneg_left H'.2 hb
  · let y := a⁻¹ • x
    have hy : ‖y‖ ≤ R := by
      simpa only [hinv,norm_realSlice_eq,y] using hnorm (realSlice x) ((norm_realSlice_le x).trans hx)
    have hxy : a • y = x := by simp [y,smul_smul,ha.ne']
    obtain ⟨hr,hh⟩ := hs y hy
    refine ⟨fun i ↦ ?_,?_⟩
    · change ((c : ℂ) * v i (L (realSlice x))).im = 0
      rw [hinv,Complex.mul_im,show (v i (realSlice y)).im = 0 from hr i]
      simp
    · have hval := he y hy
      rw [hxy] at hval
      rw [← hval,Complex.ofReal_mul,← mul_add,hh,mul_sum]
      apply sum_congr rfl
      intro i _
      change (b : ℂ) * v i (realSlice y)^2 = ((c : ℂ) * v i (L (realSlice x)))^2
      rw [hinv,mul_pow,hc₂']

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
