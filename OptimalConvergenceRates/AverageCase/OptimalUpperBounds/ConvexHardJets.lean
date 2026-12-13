import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StationaryCoefficientRows
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealSliceDerivatives
import Mathlib.Analysis.Normed.Module.Convex

/-! The hard gradients and hard Hessians are affine functions of a frozen
coefficient vector, even though the hard stationary value is nonlinear. -/

noncomputable section
open Set Metric Complex Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem coefficientObjective_analytic {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {k m : ℕ} (f : X × (Fin k → ℂ) → ℂ) (q : Fin m → X × (Fin k → ℂ) → ℂ)
    {z : X} {w : Fin k → ℂ} (hf : AnalyticAt ℂ f (z,w)) (hq : ∀ i, AnalyticAt ℂ (q i) (z,w))
    (p : Fin m → ℂ) : AnalyticAt ℂ (coefficientObjective f q) ((p,z),w) := by
  let ψ (u : ((Fin m → ℂ) × X) × (Fin k → ℂ)) := (u.1.2,u.2)
  have hψ : AnalyticAt ℂ ψ ((p,z),w) := (analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd
  apply (hf.comp (f := ψ) hψ).add
  apply Finset.analyticAt_fun_sum
  intro i _
  exact ((((ContinuousLinearMap.proj i : (Fin m → ℂ) →L[ℂ] ℂ).analyticAt p).comp
    (f := fun u ↦ u.1.1) (analyticAt_fst.comp analyticAt_fst)).mul ((hq i).comp (f := ψ) hψ))

theorem coefficient_hard_tensor_affine {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {k m : ℕ} (f : X × (Fin k → ℂ) → ℂ) (q : Fin m → X × (Fin k → ℂ) → ℂ)
    {z : X} {w : Fin k → ℂ} (hf : AnalyticAt ℂ f (z,w)) (hq : ∀ i, AnalyticAt ℂ (q i) (z,w))
    (p p' : Fin m → ℝ) {a b : ℝ} (hab : a+b=1) {j : ℕ} (v : Fin j → Fin k → ℂ) :
    let T (u : Fin m → ℝ) := iteratedFDeriv ℂ j (coefficientObjective f q) ((realSlice u,z),w)
      (fun i ↦ (0,v i))
    T (a • p+b • p') = a • T p + b • T p' := by
  intro T
  let g (u : Fin m → ℝ) (y : Fin k → ℂ) := coefficientObjective f q ((realSlice u,z),y)
  have H (u) := coefficientObjective_analytic f q hf hq (realSlice u)
  have h (u) : AnalyticAt ℂ (g u) w := (H u).comp (f := fun y ↦ ((realSlice u,z),y)) (analyticAt_const.prod analyticAt_id)
  have hT (u) : T u = iteratedFDeriv ℂ j (g u) w v := (slice_spatial_tensor (H u) v).symm
  have he : g (a • p+b • p') = a • g p + b • g p' := by
    funext y
    simp only [g,coefficientObjective,Pi.smul_apply,Pi.add_apply,realSlice,smul_eq_mul,ofReal_add,ofReal_mul,
      Complex.real_smul,mul_add,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]
    have h' : (a:ℂ)+(b:ℂ)=1 := by exact_mod_cast hab
    linear_combination -(f (z,y))*h'
  have ha : ContDiffAt ℂ j (a • g p) w := (h p).contDiffAt.const_smul a
  have hb : ContDiffAt ℂ j (b • g p') w := (h p').contDiffAt.const_smul b
  rw [hT,hT,hT,he,iteratedFDeriv_add_apply ha hb,iteratedFDeriv_const_smul_apply (h p).contDiffAt,
    iteratedFDeriv_const_smul_apply (h p').contDiffAt]
  rfl

theorem coefficient_hard_jets_affine {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {k m : ℕ} (f : X × (Fin k → ℂ) → ℂ) (q : Fin m → X × (Fin k → ℂ) → ℂ)
    {z : X} {w : Fin k → ℂ} (hf : AnalyticAt ℂ f (z,w)) (hq : ∀ i, AnalyticAt ℂ (q i) (z,w))
    (p p' : Fin m → ℝ) {a b : ℝ} (hab : a+b=1) :
    let grad (u : Fin m → ℝ) := fiberGradient (coefficientObjective f q) ((realSlice u,z),w)
    let hess (u : Fin m → ℝ) := fiberHessian (coefficientObjective f q) ((realSlice u,z),w)
    grad (a • p+b • p') = a • grad p+b • grad p' ∧
      hess (a • p+b • p') = a • hess p+b • hess p' := by
  intro grad hess
  constructor
  · ext1 i
    have H := coefficient_hard_tensor_affine f q hf hq p p' hab (fun _ : Fin 1 ↦ Pi.single i (1:ℂ))
    dsimp only [iteratedFDeriv_one_apply] at H
    simpa [grad,fiberGradient,hardGradientEval] using H
  · apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    have H := coefficient_hard_tensor_affine f q hf hq p p' hab ![u,v]
    simpa [hess,fiberHessian,iteratedFDeriv_two_apply] using H

theorem convex_hard_gradient_window {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {k m : ℕ} (f : X × (Fin k → ℂ) → ℂ) (q : Fin m → X × (Fin k → ℂ) → ℂ)
    {z : X} {w : Fin k → ℂ} (hf : AnalyticAt ℂ f (z,w)) (hq : ∀ i, AnalyticAt ℂ (q i) (z,w))
    (R : ℝ) : Convex ℝ {p : Fin m → ℝ | ‖fiberGradient (coefficientObjective f q) ((realSlice p,z),w)‖ < R} := by
  intro p hp p' hp' a b ha hb hab
  change ‖_‖ < R
  have he := (coefficient_hard_jets_affine f q hf hq p p' hab).1
  dsimp only at he
  rw [he]
  exact mem_ball_zero_iff.mp ((convex_ball (0 : Fin k → ℂ) R) (mem_ball_zero_iff.mpr hp)
    (mem_ball_zero_iff.mpr hp') ha hb hab)

theorem convex_hard_hessian_window {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {k m : ℕ} (f : X × (Fin k → ℂ) → ℂ) (q : Fin m → X × (Fin k → ℂ) → ℂ)
    {z : X} {w : Fin k → ℂ} (hf : AnalyticAt ℂ f (z,w)) (hq : ∀ i, AnalyticAt ℂ (q i) (z,w))
    (R : ℝ) : Convex ℝ {p : Fin m → ℝ | ‖fiberHessian (coefficientObjective f q) ((realSlice p,z),w)-diagonalHessian k 2‖ < R} := by
  intro p hp p' hp' a b ha hb hab
  change ‖_-_‖ < R
  have he := (coefficient_hard_jets_affine f q hf hq p p' hab).2
  dsimp only at he
  rw [he]
  exact (mem_ball_iff_norm.mp ((convex_ball (diagonalHessian k 2) R) (mem_ball_iff_norm.mpr hp)
    (mem_ball_iff_norm.mpr hp') ha hb hab))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
