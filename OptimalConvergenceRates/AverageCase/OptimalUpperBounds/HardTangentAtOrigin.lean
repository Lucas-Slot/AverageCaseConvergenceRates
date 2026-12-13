import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledHardEstimates

/-! The canonical tangent and bend obtained from the enlarged-center Hessian
and cubic use the hard and mixed rows alone. The Hessian inverse in the
normalized hard coordinates has operator norm at most one. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}

abbrev HardAmbient (E : Type*) (n : ℕ) := E × (Fin n → ℂ)

def hardHessianOperator (f : HardAmbient E n → ℂ) (z : HardAmbient E n) :
    (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
  ((hardGradientEval E n).comp (fderiv ℂ (fderiv ℂ f) z)).comp (ContinuousLinearMap.inr ℂ E _)

theorem hardHessianOperator_lower (f : HardAmbient E n → ℂ) (z : HardAmbient E n)
    (hH : ‖fiberHessian f z-diagonalHessian n 2‖ ≤ 1) (u : Fin n → ℂ) :
    ‖u‖ ≤ ‖hardHessianOperator f z u‖ := by
  let L := hardHessianOperator f z
  let Q := fiberHessian f z-diagonalHessian n 2
  have H : ‖L u-(2:ℂ) • u‖ ≤ ‖u‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    let e : Fin n → ℂ := Pi.single i 1
    have he : ‖e‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun j ↦ by
      by_cases hj : j=i <;> simp [e,Pi.single_apply,hj,Ne.symm])
    have hv : L u i-(2:ℂ)*u i=Q u e := by
      change fiberHessian f z u e-2*u i=fiberHessian f z u e-diagonalHessian n 2 u e
      rw [diagonalHessian_axis]
    exact (hv ▸ ((Q u).le_opNorm e)).trans ((mul_le_of_le_one_right (norm_nonneg _) he).trans
      ((Q.le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg u) hH)))
  have ht := norm_add_le ((2:ℂ) • u-L u) (L u)
  rw [sub_add_cancel,norm_sub_rev,norm_smul] at ht
  norm_num only [Complex.norm_ofNat] at ht
  change ‖u‖ ≤ ‖L u‖
  linarith

def hardHessianEquiv (f : HardAmbient E n → ℂ) (z : HardAmbient E n) (hH : ‖fiberHessian f z-diagonalHessian n 2‖ ≤ 1) :
    (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ) := by
  let L := hardHessianOperator f z
  have hi : Function.Injective L := by
    intro u v huv
    have H := hardHessianOperator_lower f z hH (u-v)
    change ‖u-v‖ ≤ ‖L (u-v)‖ at H
    rw [map_sub,huv,sub_self,norm_zero] at H
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm H (norm_nonneg _)))
  exact (LinearEquiv.ofBijective L.toLinearMap ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv

theorem hardHessianEquiv_apply (f : HardAmbient E n → ℂ) (z) (hH : ‖fiberHessian f z-diagonalHessian n 2‖ ≤ 1) (u) :
    hardHessianEquiv f z hH u=hardGradientEval E n (fderiv ℂ (fderiv ℂ f) z (0,u)) := rfl

theorem hardHessianEquiv_inverse_norm (f : HardAmbient E n → ℂ) (z) (hH : ‖fiberHessian f z-diagonalHessian n 2‖ ≤ 1) :
    ‖(hardHessianEquiv f z hH).symm.toContinuousLinearMap‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  let T := hardHessianEquiv f z hH
  have H := hardHessianOperator_lower f z hH (T.symm u)
  change ‖T.symm u‖ ≤ ‖T (T.symm u)‖ at H
  change ‖T.symm u‖ ≤ 1*‖u‖
  simpa only [ContinuousLinearEquiv.apply_symm_apply,one_mul] using H

def centralHardTangent (f : HardAmbient E n → ℂ) (hH : ‖fiberHessian f 0-diagonalHessian n 2‖ ≤ 1) (u : E) :
    HardAmbient E n :=
  (u,-(hardHessianEquiv f 0 hH).symm (hardGradientEval E n (fderiv ℂ (fderiv ℂ f) 0 (u,0))))

def centralHardBend (f : HardAmbient E n → ℂ) (hH : ‖fiberHessian f 0-diagonalHessian n 2‖ ≤ 1)
    (ℓ : HardAmbient E n) : HardAmbient E n :=
  (0,(-1/2:ℂ) • (hardHessianEquiv f 0 hH).symm
    (hardGradientEval E n (fderiv ℂ (fderiv ℂ (fderiv ℂ f)) 0 ℓ ℓ)))

theorem central_tangent_row (f : HardAmbient E n → ℂ) (hH : ‖fiberHessian f 0-diagonalHessian n 2‖ ≤ 1) (u : E) :
    hardGradientEval E n (fderiv ℂ (fderiv ℂ f) 0 (centralHardTangent f hH u))=0 := by
  let A := hardGradientEval E n
  let H := fderiv ℂ (fderiv ℂ f) 0
  let L := hardHessianEquiv f 0 hH
  have he : centralHardTangent f hH u=(u,0)+(0,-L.symm (A (H (u,0)))) := by simp [centralHardTangent,L,A,H]
  rw [he,map_add,map_add]
  change A (H (u,0))+L (-L.symm (A (H (u,0))))=0
  simp

theorem central_bend_row (f : HardAmbient E n → ℂ) (hH : ‖fiberHessian f 0-diagonalHessian n 2‖ ≤ 1)
    (ℓ : HardAmbient E n) :
    let T := fderiv ℂ (fderiv ℂ (fderiv ℂ f)) 0
    hardGradientEval E n (T ℓ ℓ+(2:ℂ) • fderiv ℂ (fderiv ℂ f) 0 (centralHardBend f hH ℓ))=0 := by
  intro T
  let A := hardGradientEval E n
  let L := hardHessianEquiv f 0 hH
  rw [map_add,map_smul]
  change A (T ℓ ℓ)+(2:ℂ) • L ((-1/2:ℂ) • L.symm (A (T ℓ ℓ)))=0
  rw [map_smul,ContinuousLinearEquiv.apply_symm_apply,smul_smul]
  norm_num

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
