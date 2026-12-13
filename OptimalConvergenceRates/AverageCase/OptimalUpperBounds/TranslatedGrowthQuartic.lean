import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.CenteredGrowthQuartic

/-! Uniform Taylor models of the scaled objective at all real centers in
a fixed disk. The physical parent ball has radius one. -/

noncomputable section
open Set Metric Complex MvPolynomial
open scoped ComplexOrder
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem translated_growth_quartic {f : (Fin 2 → ℂ) → ℂ} {M F r B : ℝ}
    (hM : 0 ≤ M) (hF : 0 ≤ F) (hr : 0 < r) (hr' : r ≤ 1/8) (hBr : r*B ≤ 1/2)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) (hb : ∀ z ∈ closedBall 0 1, ‖f z‖ ≤ M^2)
    (hn : ∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1 → 0 ≤ f (realSlice x))
    (hval : ∀ x : Fin 2 → ℝ, ‖x‖ ≤ (B+1)*r → (f (realSlice x)).re ≤ F^2*r^4)
    (a : Fin 2 → ℝ) (ha : ‖a‖ ≤ B) :
    let M' := 4*M
    let K := 162*(2*M'^2+2*(16*M')*(2*F+16*M'))
    ∃ Q : MvPolynomial (Fin 2) ℝ, Q.totalDegree ≤ 4 ∧
      (∀ x, -(K*r*(1+squaredDistance a x)^2) ≤ eval x Q) ∧
      ∀ z, 2*r*‖z-realSlice a‖ ≤ 1/8 →
        ‖normalizedResidual f r z-complexPolynomialValue Q z‖ ≤ 667648*M'^2*r*‖z-realSlice a‖^5 := by
  intro M' K
  let Y (z : Fin 2 → ℂ) := (r:ℂ) • realSlice a+(1/2:ℂ) • z
  let YR (x : Fin 2 → ℝ) := r • a+(1/2:ℝ) • x
  let g (z : Fin 2 → ℂ) := (16:ℂ)*f (Y z)
  have he (x : Fin 2 → ℝ) : Y (realSlice x)=realSlice (YR x) := by
    funext i
    simp [Y,YR,realSlice,smul_eq_mul]
  have hy (z : Fin 2 → ℂ) : ‖Y z‖ ≤ r*B+(1/2)*‖z‖ := by
    have hu := norm_add_le ((r:ℂ) • realSlice a) ((1/2:ℂ) • z)
    simp only [norm_smul,Complex.norm_real,Real.norm_of_nonneg hr.le,norm_realSlice_eq,norm_div,norm_one,
      Complex.norm_ofNat] at hu
    exact hu.trans (add_le_add (mul_le_mul_of_nonneg_left ha hr.le) le_rfl)
  have hymap (z : Fin 2 → ℂ) (hz : z ∈ closedBall 0 1) : Y z ∈ closedBall 0 1 :=
    mem_closedBall_zero_iff.mpr (by linarith only [hy z,mem_closedBall_zero_iff.mp hz,hBr])
  have hyR (x : Fin 2 → ℝ) : ‖YR x‖ ≤ r*B+(1/2)*‖x‖ := by
    have H := hy (realSlice x)
    rwa [he,norm_realSlice_eq,norm_realSlice_eq] at H
  have haY (z : Fin 2 → ℂ) : AnalyticAt ℂ Y z :=
    by dsimp [Y]; fun_prop
  obtain ⟨Q,hdeg,hglobal,htail⟩ := centered_growth_quartic (f := g) (show 0 ≤ M' by dsimp [M']; positivity) hF
    (by positivity : 0 < 2*r) (by linarith only [hr']) (fun z hz ↦
      analyticAt_const.mul ((hf _ (hymap z hz)).comp (haY z))) (fun z hz ↦ by
      change ‖(16:ℂ)*f (Y z)‖ ≤ _
      rw [norm_mul,Complex.norm_ofNat]
      exact (mul_le_mul_of_nonneg_left (hb _ (hymap z hz)) (by norm_num : (0:ℝ) ≤ 16)).trans_eq (by dsimp only [M']; ring))
    (fun x hx ↦ by
      change 0 ≤ (16:ℂ)*f (Y (realSlice x))
      rw [he]
      exact mul_nonneg (by norm_num) (hn _ (by linarith only [hyR x,hx,hBr])))
    (fun x hx ↦ by
      change ((16:ℂ)*f (Y (realSlice x))).re ≤ _
      rw [he,Complex.mul_re]
      norm_num only [Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero]
      have h := hval (YR x) (by linarith only [hyR x,hx])
      linarith only [h]) a
  refine ⟨Q,hdeg,fun x ↦ (le_of_eq ?_).trans (hglobal x),?_⟩
  · dsimp [K]; ring
  · intro z hz
    have ht := htail z hz
    have hz' : Y ((↑(2*r):ℂ) • (z-realSlice a))=(r:ℂ) • z := by
      funext i
      simp [Y,realSlice,smul_eq_mul]; ring
    have heq : ((↑(2*r):ℂ)^4)⁻¹*g ((↑(2*r):ℂ) • (z-realSlice a))=normalizedResidual f r z := by
      dsimp only [g]
      rw [hz']
      simp only [normalizedResidual,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_inv,Complex.ofReal_ofNat]
      field_simp
      <;> ring
    rw [heq] at ht
    exact ht.trans_eq (by ring)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
