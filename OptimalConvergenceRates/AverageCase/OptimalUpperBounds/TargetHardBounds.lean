import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ReferenceHardBounds

/-! The hard derivative tests in a sheared outer target chart. The outer
soft scale may be chosen after the complex hard radius is fixed. -/

noncomputable section
open Set Metric Complex Filter Finset
open scoped Topology
open OptimalConvergenceRates.SphereBallTransfers OptimalConvergenceRates.QuarticConvergence
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem physicalCoefficientForm_mem_fiber {h d : ℕ} (hd : 4 ≤ 2*d) (p : Fin (3+h) → ℝ)
    (U : ChartFrame (3+h)) (T : ChartFrame 2) (m g : ℝ) (G : Form ((3+h)+1) (2*d)) (u : Fin 12 → ℝ) :
    physicalCoefficientForm hd p U T m g G u-G ∈ hardPlaneKernel p U := by
  rw [physicalCoefficientForm,add_sub_cancel_left]
  apply Submodule.sum_mem
  intro i _
  exact (hardPlaneKernel p U).smul_mem _ (pureSoftJet_mem_hardPlaneKernel ((binaryJetDegree_le i).2.trans hd)
    (by have H := (binaryJetDegree_le i).1; omega) p U _ (normalizedSoftPolynomial_homogeneous T m g i))

theorem target_hard_jets {h d : ℕ} {a δ c B R t H J M Q V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
    {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
    (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V) (G : Form ((3+h)+1) (2*d))
    (T : ChartFrame 2) (z : Fin 2 → ℂ) (w : Fin (1+h) → ℂ)
    (hg : AnalyticAt ℂ (S.referenceObjective G) (complexFrame T z,w)) :
    let μ : ℝ := 2/(δ^2*a^4)
    let f := S.targetValue T μ G
    let g := S.referenceObjective G
    fiberGradient f (z,w) = fiberGradient g (complexFrame T z,w) ∧
      fiberHessian f (z,w) = fiberHessian g (complexFrame T z,w) := by
  intro μ f g
  let κ := (μ:ℂ)*(spherePolyMin G.toMvPolynomial : ℂ)
  let N (v : (Fin 2 → ℂ) × (Fin (1+h) → ℂ)) := g v+κ
  have he (v : (Fin 2 → ℂ) × (Fin (1+h) → ℂ)) : f v = N (complexFrame T v.1,v.2) := by
    change (μ:ℂ)*_ = (μ:ℂ)*(_-_)+(μ:ℂ)*_
    ring
  have hN : AnalyticAt ℂ N (complexFrame T z,w) := hg.add analyticAt_const
  have hf : AnalyticAt ℂ f (z,w) := by
    rw [funext he]
    exact hN.comp (f := fun u : (Fin 2 → ℂ) × (Fin (1+h) → ℂ) ↦ (complexFrame T u.1,u.2))
      ((((complexFrame T).comp (ContinuousLinearMap.fst ℂ _ _)).prod (ContinuousLinearMap.snd ℂ _ _)).analyticAt (z,w))
  have H := hard_jets_of_slice_eq hf hN (Filter.Eventually.of_forall (fun y ↦ he (z,y)))
  have hD : fderiv ℂ N = fderiv ℂ g := funext fun _ ↦ fderiv_add_const _
  simpa only [fiberGradient,fiberHessian,hD] using H

theorem target_hard_bounds (h d : ℕ) (hd : 1 ≤ d) {c δ R t M L : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (ht : 0 < t) (hM : 0 ≤ M) :
    ∃ bMax : ℝ, 0 < bMax ∧ ∀ {τ : ℝ}, 0 < τ → ∃ η : ℝ, 0 < η ∧ η ≤ τ ∧
      ∀ {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)}, ‖frameParameters p U‖ ≤ L →
      ∀ {F G : Form ((3+h)+1) (2*d)} {P P' : StoppingInput (3+h)} {a b B H J Q V : ℝ}
        (ha : 0 < a) (hb : 0 < b), a ≤ 1 →
        ∀ (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
          (S' : SampledPlanarResidual G p U P' b δ hb hδ c B R t H J M Q V),
          a ≤ 2*b → b ≤ 2*a → G-F ∈ hardPlaneKernel p U → P.r/a ≤ η →
          ∀ (T : ChartFrame 2) (z : Fin 2 → ℂ), ‖complexFrame T z‖ ≤ η →
          let f := S.targetValue T (2/(δ^2*a^4)) G
          ‖fiberGradient f (z,0)‖ < τ ∧
            ∀ w ∈ closedBall 0 bMax, ‖fiberHessian f (z,w)-diagonalHessian (1+h) 2‖ < 1 := by
  obtain ⟨r,C,hr,hC,H⟩ := reference_hard_bounds (c := c) (L := L) h d hd hδ hR ht hM
  let bMax := min r (1/(4*C))
  have hbMax : 0 < bMax := lt_min hr (by positivity)
  have hbC := (le_div_iff₀ (by positivity : 0 < 4*C)).mp (min_le_right .. : bMax ≤ 1/(4*C))
  refine ⟨bMax,hbMax,?_⟩
  intro τ hτ
  let η := min (min τ 1) (min bMax (τ/(4*C)))
  have hη : 0 < η := lt_min (lt_min hτ zero_lt_one) (lt_min hbMax (by positivity))
  have hη₁ : η ≤ 1 := (min_le_left ..).trans (min_le_right ..)
  have hηb : η ≤ bMax := (min_le_right ..).trans (min_le_left ..)
  have hηC := (le_div_iff₀ (by positivity : 0 < 4*C)).mp ((min_le_right ..).trans (min_le_right ..) : η ≤ τ/(4*C))
  refine ⟨η,hη,(min_le_left ..).trans (min_le_left ..),?_⟩
  intro p U hp F G P P' a b B H₀ J Q V ha hb ha₁ S S' hab hba hGF hσ T z hz f
  have hdisk (w : Fin (1+h) → ℂ) (hw : ‖w‖ ≤ bMax) : ‖(complexFrame T z,w)‖ ≤ bMax := max_le (hz.trans hηb) hw
  have hb (w : Fin (1+h) → ℂ) (hw : ‖w‖ ≤ bMax) := H hp ha hb ha₁ S S' hab hba hGF
    (complexFrame T z,w) ((hdisk w hw).trans (min_le_left ..))
  have h₀ : ‖(0 : Fin (1+h) → ℂ)‖ ≤ bMax := by simpa using hbMax.le
  constructor
  · rw [(target_hard_jets S G T z 0 (hb 0 h₀).1).1]
    apply (hb 0 h₀).2.1.trans_lt
    rw [Prod.norm_mk,norm_zero,max_eq_left (norm_nonneg _)]
    have hs := (sq_le (div_nonneg P.threshold_pos.le ha.le) (hσ.trans hη₁)).trans hσ
    nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hs hz) hC.le,hηC,hτ]
  · intro w hw
    have hw' := mem_closedBall_zero_iff.mp hw
    rw [(target_hard_jets S G T z w (hb w hw').1).2]
    apply (hb w hw').2.2.trans_lt
    nlinarith only [mul_le_mul_of_nonneg_left (hdisk w hw') hC.le,hbC]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
