import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HardTangentAtOrigin

/-! Stability of the tangent and bend when the true stationary point is
replaced by the enlarged center. The estimates use the Hessian inverse
only at the enlarged center. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}

private theorem hard_vertical_lower (f : HardAmbient E n → ℂ)
    (hH : ‖fiberHessian f 0-diagonalHessian n 2‖ ≤ 1) (v : HardAmbient E n) (hv : v.1=0) :
    ‖v‖ ≤ ‖hardGradientEval E n (fderiv ℂ (fderiv ℂ f) 0 v)‖ := by
  obtain ⟨x,u⟩ := v
  change x=0 at hv
  subst x
  change ‖((0:E),u)‖ ≤ ‖hardHessianOperator f 0 u‖
  simpa only [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)] using hardHessianOperator_lower f 0 hH u

theorem hard_tangent_comparison (f : HardAmbient E n → ℂ) (hH : ‖fiberHessian f 0-diagonalHessian n 2‖ ≤ 1)
    (x ℓ : HardAmbient E n) (hs : hardGradientEval E n (fderiv ℂ (fderiv ℂ f) x ℓ)=0) :
    ‖ℓ-centralHardTangent f hH ℓ.1‖ ≤
      ‖fderiv ℂ (fderiv ℂ f) 0-fderiv ℂ (fderiv ℂ f) x‖*‖ℓ‖ := by
  let ℓ₀ := centralHardTangent f hH ℓ.1
  let A := hardGradientEval E n
  let B := fderiv ℂ (fderiv ℂ f)
  have he : A (B 0 (ℓ-ℓ₀)) = A ((B 0-B x) ℓ) := by
    rw [map_sub,map_sub,ContinuousLinearMap.sub_apply,map_sub]
    change A (B 0 ℓ)-hardGradientEval E n (fderiv ℂ (fderiv ℂ f) 0 (centralHardTangent f hH ℓ.1))=A (B 0 ℓ)-_
    rw [central_tangent_row,hs]
  calc _ ≤ ‖A (B 0 (ℓ-ℓ₀))‖ := hard_vertical_lower f hH _ (by change ℓ.1-ℓ.1=0; abel)
       _ = _ := congrArg norm he
       _ ≤ _ := (hardGradientEval_bound _).trans ((B 0-B x).le_opNorm _)

theorem hard_bend_comparison (f : HardAmbient E n → ℂ) (hH : ‖fiberHessian f 0-diagonalHessian n 2‖ ≤ 1)
    (x ℓ w : HardAmbient E n) (hw : w.1=0) :
    let A := hardGradientEval E n
    let B := fderiv ℂ (fderiv ℂ f)
    let T := fderiv ℂ B
    let ℓ₀ := centralHardTangent f hH ℓ.1
    let w₀ := centralHardBend f hH ℓ₀
    A (T x ℓ ℓ+(2:ℂ) • B x w)=0 →
    2*‖w-w₀‖ ≤ ‖T 0‖*(‖ℓ₀‖+‖ℓ‖)*‖ℓ-ℓ₀‖+
      ‖T 0-T x‖*‖ℓ‖^2+2*‖B 0-B x‖*‖w‖ := by
  intro A B T ℓ₀ w₀ hstat
  have hc : A (T 0 ℓ₀ ℓ₀+(2:ℂ) • B 0 w₀)=0 := central_bend_row f hH ℓ₀
  have he : (2:ℂ) • A (B 0 (w-w₀)) =
      A (T 0 (ℓ₀-ℓ) ℓ₀+T 0 ℓ (ℓ₀-ℓ)+(T 0-T x) ℓ ℓ+(2:ℂ) • (B 0-B x) w) := by
    simp only [map_add,map_smul] at hc hstat
    simp only [map_add,map_sub,map_smul,ContinuousLinearMap.sub_apply,smul_sub]
    calc _ = ((2:ℂ) • A (B 0 w)-(2:ℂ) • A (B 0 w₀))+(A (T 0 ℓ₀ ℓ₀)+(2:ℂ) • A (B 0 w₀))-
             (A (T x ℓ ℓ)+(2:ℂ) • A (B x w)) := by rw [hc,hstat,add_zero,sub_zero]
         _ = _ := by abel
  have hv := hard_vertical_lower f hH (w-w₀) (by change w.1-0=0; rw [hw,sub_zero])
  have hb (Z : HardAmbient E n →L[ℂ] HardAmbient E n →L[ℂ] HardAmbient E n →L[ℂ] ℂ)
      (u v : HardAmbient E n) : ‖Z u v‖ ≤ ‖Z‖*‖u‖*‖v‖ :=
    ((Z u).le_opNorm _).trans (mul_le_mul_of_nonneg_right (Z.le_opNorm _) (norm_nonneg _))
  have hl := hb (T 0) (ℓ₀-ℓ) ℓ₀
  have hr := hb (T 0) ℓ (ℓ₀-ℓ)
  rw [norm_sub_rev ℓ₀ ℓ] at hl hr
  have hm := hb (T 0-T x) ℓ ℓ
  have hs : ‖(2:ℂ) • (B 0-B x) w‖ ≤ 2*(‖B 0-B x‖*‖w‖) := by
    rw [norm_smul,Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left ((B 0-B x).le_opNorm _) (by norm_num)
  calc 2*‖w-w₀‖ ≤ ‖(2:ℂ) • A (B 0 (w-w₀))‖ := by rw [norm_smul,Complex.norm_ofNat]; linarith
       _ = _ := congrArg norm he
       _ ≤ _ := by
         apply (hardGradientEval_bound _).trans
         apply (norm_add_le ..).trans
         apply (add_le_add (norm_add_le ..) hs).trans
         apply (add_le_add (add_le_add (norm_add_le ..) hm) le_rfl).trans
         nlinarith only [hl,hr]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
