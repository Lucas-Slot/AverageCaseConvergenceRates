import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TransversePencilTest

/-! A failed test controls the signed depth of the weak quadratic.
For negative depth, one real ordinate suffices. Positive depth uses
the retained matrix pencil with the same larger-disk errors. -/

noncomputable section

open Set Metric Complex Polynomial Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem transverse_negative_depth {δ : ℝ} (hd : δ ≤ 0) (R A B : BidiskWiener)
    (hn : 0 ≤ (transverseProfile δ R A B (0 : ℝ) (1/2 : ℝ)).re) :
    |δ| ≤ 4*(|R (0,0)|+‖A‖) := by
  have he : (horizontalQuartic R).eval 0 = R (0,0) := by
    simp [horizontalQuartic,Finset.sum_range_succ,eval_monomial]
  have h := wienerEval_norm A (z := (0,(1/2 : ℂ)/4)) (by norm_num [Prod.norm_def,norm_div])
  have hr := (Complex.re_le_norm _).trans h
  have hx : intervalPolyValue (horizontalQuartic R) 0 = ((R (0,0) : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_zero,he] using intervalPolyValue_real (horizontalQuartic R) 0
  norm_num [transverseProfile,hx,Complex.add_re,← Complex.ofReal_mul,← Complex.ofReal_pow] at hn
  rw [abs_of_nonpos hd]
  linarith only [hn,hr,le_abs_self (R (0,0))]

theorem failed_transverse_depth (N : ℕ) {δ : ℝ} (hd : δ ≤ 1/2) (R A B : BidiskWiener)
    (hR : ‖R‖ ≤ 1/4096)
    (hn : ∀ x y : ℝ, ‖((x : ℂ),(y : ℂ))‖ ≤ 1/2 → 0 ≤ (transverseProfile δ R A B x y).re)
    (hfail : ¬ ∃ m ≤ 8*(N+5)+1, LocalSquareFactors
      (fun z : Fin 2 → ℂ ↦ transverseProfile δ R A B (z 0) (z 1))
      (1/16) ((3/4)^(N+3)) (384*9^(N+4)) m) :
    |δ| ≤ 2^40*(N+2 : ℝ)^2*(|R (0,0)|+(R (1,0))^2+‖A‖+‖B‖^2) := by
  let β := transverseTolerance N
  let S := |R (0,0)|+(R (1,0))^2+‖A‖+‖B‖^2
  have hS : 0 ≤ S := by dsimp [S]; positivity
  obtain ⟨hb,hb',_⟩ := transverseTolerance_bounds N
  have hb₁ : β ≤ 1 := hb'.trans (by norm_num)
  have heq : β^2*(2^40*(N+2 : ℝ)^2) = 1 := by
    dsimp [β,transverseTolerance]
    field_simp
    <;> ring
  by_cases h : 0 < δ
  · rw [abs_of_pos h]
    let t := Real.sqrt δ
    have ht : 0 < t := Real.sqrt_pos.mpr h
    have hsq : t^2 = δ := Real.sq_sqrt h.le
    by_contra! hbad
    have H := mul_le_mul_of_nonneg_left hbad.le (sq_nonneg β)
    rw [← mul_assoc,heq,one_mul,← hsq] at H
    have hb₂ := mul_le_of_le_one_right hb.le hb₁
    have hq : β^2*t^2 ≤ β*t^2 :=
      mul_le_mul_of_nonneg_right (by simpa only [sq] using! hb₂) (sq_nonneg _)
    have hq' : β*t^2 ≤ t^2/4096 := by
      exact (mul_le_mul_of_nonneg_right (hb'.trans (by norm_num : (1/2^20 : ℝ) ≤ 1/4096)) (sq_nonneg _)).trans_eq (by ring)
    have hsmall₀ : |R (0,0)| ≤ t^2/4096 := by
      linarith only [H,hq,hq',sq_nonneg (R (1,0)),norm_nonneg A,sq_nonneg ‖B‖]
    have hA : ‖A‖ ≤ β*t^2 := by linarith only [H,hq,abs_nonneg (R (0,0)),sq_nonneg (R (1,0)),sq_nonneg ‖B‖]
    have hsmall₁ : |R (1,0)| ≤ β*t := by
      apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (mul_nonneg hb.le ht.le)
      rw [sq_abs,mul_pow]
      linarith only [H,abs_nonneg (R (0,0)),norm_nonneg A,sq_nonneg ‖B‖]
    have hB : ‖B‖ ≤ β*t := by
      apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (mul_nonneg hb.le ht.le)
      rw [mul_pow]
      linarith only [H,abs_nonneg (R (0,0)),norm_nonneg A,sq_nonneg (R (1,0))]
    have h₁ : β*t ≤ t/4096 := (mul_le_mul_of_nonneg_right (hb'.trans
      (by norm_num : (1/2^20 : ℝ) ≤ 1/4096)) ht.le).trans_eq (by ring)
    apply hfail
    rw [← hsq] at hn ⊢
    exact transverse_pencil_test N ht (by rwa [hsq]) R A B hR hsmall₀ (hsmall₁.trans h₁) hA hB hn
  · have hh := transverse_negative_depth (le_of_not_gt h) R A B (hn 0 (1/2) (by norm_num [Prod.norm_def]))
    have hK : 4 ≤ 2^40*(N+2 : ℝ)^2 := by
      have hN : 1 ≤ (N+2 : ℝ) := by linarith only [Nat.cast_nonneg (α := ℝ) N]
      have h₂ := one_le_pow₀ (n := 2) hN
      linarith only [h₂]
    apply hh.trans
    have he : |R (0,0)|+‖A‖ ≤ S := by dsimp [S]; linarith only [sq_nonneg (R (1,0)),sq_nonneg ‖B‖]
    exact mul_le_mul hK he (add_nonneg (abs_nonneg _) (norm_nonneg _)) (by positivity)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
