import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FlatChartJets

/-! The derivative and the whole Hessian, including mixed soft and hard
rows, are determined by the first two diagonal Taylor rows. -/

noncomputable section
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem first_two_derivatives_of_diagonal_rows {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → ℂ} {p q : FormalMultilinearSeries ℂ E ℂ}
    (hp : HasFPowerSeriesAt f p 0) (hq : HasFPowerSeriesAt g q 0)
    (h₁ : ∀ v, p 1 (fun _ ↦ v) = q 1 (fun _ ↦ v))
    (h₂ : ∀ v, p 2 (fun _ ↦ v) = q 2 (fun _ ↦ v)) :
    fderiv ℂ f 0=fderiv ℂ g 0 ∧ fderiv ℂ (fderiv ℂ f) 0=fderiv ℂ (fderiv ℂ g) 0 := by
  constructor
  · rw [hp.fderiv_eq,hq.fderiv_eq]
    ext v
    exact h₁ v
  · let S := fderiv ℂ (fderiv ℂ f) 0
    let T := fderiv ℂ (fderiv ℂ g) 0
    have hS (v w : E) : S v w=S w v := hp.analyticAt.contDiffAt.isSymmSndFDerivAt_of_omega v w
    have hT (v w : E) : T v w=T w v := hq.analyticAt.contDiffAt.isSymmSndFDerivAt_of_omega v w
    obtain ⟨_,hpf⟩ := hp
    obtain ⟨_,hqf⟩ := hq
    have hh (v : E) : S v v=T v v := by
      have H := (hpf.factorial_smul v 2).symm.trans ((congrArg (fun z : ℂ ↦ Nat.factorial 2 • z) (h₂ v)).trans (hqf.factorial_smul v 2))
      simpa only [iteratedFDeriv_two_apply] using H
    ext v w
    have H := hh (v+w)
    simp only [map_add,ContinuousLinearMap.add_apply,hS w v,hT w v,hh v,hh w] at H
    change S v w=T v w
    linear_combination (1/2 : ℂ)*H

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
