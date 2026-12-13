import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StationaryFiberTaylor
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FullParentGradient

/-! The exact gradient and the hard Hessian of an affine sampled chart
in the parent coordinates, including its change of amplitude. -/

noncomputable section
open Complex Set Metric Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem affine_linear_hessian {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] {f : Y → ℂ} (o : Y) (L : X →L[ℂ] Y)
    (w : ℂ) (v : X) (ha : AnalyticAt ℂ f (o+L v)) :
    fderiv ℂ (fderiv ℂ (fun u ↦ w*f (o+L u))) v =
      w • ((fderiv ℂ (fderiv ℂ f) (o+L v)).bilinearComp L L) := by
  let S := w • ContinuousLinearMap.id ℂ ℂ
  let F (z : Y) := f (o+z)
  have hF : AnalyticAt ℂ F (L v) := ha.comp (analyticAt_const.add analyticAt_id)
  have hh : AnalyticAt ℂ (F ∘ L) v := hF.comp (L.analyticAt _)
  have hfun : (fun u ↦ w*f (o+L u))=S ∘ (F ∘ L) := rfl
  ext p q
  have H := analytic_tensor_right L hF ![p,q]
  have H' := congrArg (fun T : ContinuousMultilinearMap ℂ (fun _ : Fin 2 ↦ X) ℂ ↦ T ![p,q])
    (S.iteratedFDeriv_comp_left hh.contDiffAt (i := 2) le_rfl)
  rw [← hfun] at H'
  change iteratedFDeriv ℂ 2 _ v ![p,q]=w*iteratedFDeriv ℂ 2 (F ∘ L) v ![p,q] at H'
  rw [H] at H'
  simp only [F,iteratedFDeriv_comp_add_left,iteratedFDeriv_two_apply,Fin.isValue,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.head_cons] at H'
  exact H'

def parentGraphChart {k : ℕ} (f : (Fin (2+k) → ℂ) → ℂ) (o : Fin (2+k) → ℂ)
    (S : (Fin 2 → ℂ) →L[ℂ] (Fin (2+k) → ℂ)) (B : (Fin k → ℂ) →L[ℂ] (Fin 2 → ℂ))
    (w : ℂ) (z : (Fin 2 → ℂ) × (Fin k → ℂ)) := w*f (o+S z.1+hardGraphEmbedding B z.2)

theorem parentGraphChart_analytic {k : ℕ} (f : (Fin (2+k) → ℂ) → ℂ) (o : Fin (2+k) → ℂ)
    (S : (Fin 2 → ℂ) →L[ℂ] (Fin (2+k) → ℂ)) (B : (Fin k → ℂ) →L[ℂ] (Fin 2 → ℂ)) (w : ℂ)
    (z : (Fin 2 → ℂ) × (Fin k → ℂ)) (ha : AnalyticAt ℂ f (o+S z.1+hardGraphEmbedding B z.2)) :
    AnalyticAt ℂ (parentGraphChart f o S B w) z := by
  change AnalyticAt ℂ (fun u : (Fin 2 → ℂ) × (Fin k → ℂ) ↦ w*f (o+S u.1+hardGraphEmbedding B u.2)) z
  exact analyticAt_const.mul (ha.comp (f := fun u : (Fin 2 → ℂ) × (Fin k → ℂ) ↦ o+S u.1+hardGraphEmbedding B u.2)
    ((analyticAt_const.add ((S.analyticAt _).comp analyticAt_fst)).add
      (((hardGraphEmbedding B).analyticAt _).comp analyticAt_snd)))

theorem parentGraphChart_hessian {k : ℕ} (f : (Fin (2+k) → ℂ) → ℂ) (o : Fin (2+k) → ℂ)
    (S : (Fin 2 → ℂ) →L[ℂ] (Fin (2+k) → ℂ)) (B : (Fin k → ℂ) →L[ℂ] (Fin 2 → ℂ)) (w : ℂ)
    (x : Fin 2 → ℂ) (v : Fin k → ℂ) (ha : AnalyticAt ℂ f (o+S x+hardGraphEmbedding B v)) :
    let L := hardGraphEmbedding B
    fiberHessian (parentGraphChart f o S B w) (x,v)=w • ((fderiv ℂ (fderiv ℂ f) (o+S x+L v)).bilinearComp L L) := by
  intro L
  have hg := parentGraphChart_analytic f o S B w (x,v) ha
  have hh := affine_fiber_hessian (f := parentGraphChart f o S B w) x 0 v (by simpa using hg)
  simp only [zero_add] at hh
  rw [← hh]
  exact affine_linear_hessian (o+S x) L w v ha

theorem parentGraphChart_gradient {k : ℕ} (f : (Fin (2+k) → ℂ) → ℂ) (o : Fin (2+k) → ℂ)
    (S : (Fin 2 → ℂ) →L[ℂ] (Fin (2+k) → ℂ)) (B : (Fin k → ℂ) →L[ℂ] (Fin 2 → ℂ)) (w : ℂ)
    (x : Fin 2 → ℂ) (v : Fin k → ℂ) (ha : AnalyticAt ℂ f (o+S x+hardGraphEmbedding B v)) :
    ‖fiberGradient (parentGraphChart f o S B w) (x,v)‖ ≤ ‖w‖*‖fderiv ℂ f (o+S x+hardGraphEmbedding B v)‖*max 1 ‖B‖ := by
  let L := hardGraphEmbedding B
  let T := S.coprod L
  have hT : HasFDerivAt (fun z : (Fin 2 → ℂ) × (Fin k → ℂ) ↦ o+S z.1+L z.2) T (x,v) := by
    simpa [T,Function.comp_def,add_assoc] using (T.hasFDerivAt (x := (x,v))).const_add o
  have h := (ha.differentiableAt.hasFDerivAt.comp (x,v) hT).const_mul w
  have hh : fderiv ℂ (parentGraphChart f o S B w) (x,v)=_ := h.fderiv
  apply (pi_norm_le_iff_of_nonneg (by positivity [zero_le_one.trans (le_max_left (1:ℝ) ‖B‖)])).mpr
  intro i
  let e : Fin k → ℂ := Pi.single i 1
  have he : ‖e‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr (by
    intro j
    by_cases hj : j=i <;> simp [e,Pi.single_apply,hj,Ne.symm])
  change ‖fderiv ℂ (parentGraphChart f o S B w) (x,v) (0,e)‖ ≤ _
  rw [hh]
  change ‖w*(fderiv ℂ f (o+S x+L v) (T (0,e)))‖ ≤ _
  have hid : T (0,e)=L e := by simp [T]
  rw [hid,norm_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact ((fderiv ℂ f _).le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((L.le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) he).trans (hardGraphEmbedding_norm B))) (norm_nonneg _))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
