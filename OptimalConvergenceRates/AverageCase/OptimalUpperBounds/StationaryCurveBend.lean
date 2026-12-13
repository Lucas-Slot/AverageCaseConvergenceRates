import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ParabolaTaylorTensor
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! The two differentiated hard-stationarity equations. The tangent
is orthogonal to the hard space for the actual Hessian, and twice
the bend solves the hard Hessian equation with the cubic right-hand side. -/

noncomputable section

open Set Metric Filter Complex
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem curve_series_first_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {g : ℂ → E} {s : FormalMultilinearSeries ℂ ℂ E} (hs : HasFPowerSeriesAt g s 0) :
    deriv g 0=s.coeff 1 ∧ deriv (deriv g) 0=(2:ℂ) • s.coeff 2 := by
  obtain ⟨ρ,H⟩ := hs
  have he (k : ℕ) : iteratedDeriv k g 0=k.factorial • s.coeff k := by
    rw [iteratedDeriv_eq_iteratedFDeriv]
    exact (H.factorial_smul (1:ℂ) k).symm
  constructor
  · simpa only [iteratedDeriv_one,Nat.factorial_one,one_smul] using he 1
  · have H₂ := he 2
    rw [show (2:ℕ).factorial=2 by decide,show iteratedDeriv 2 g=deriv (deriv g) by
      rw [show 2=1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one]] at H₂
    simpa only [two_smul] using H₂

theorem stationary_functional_curve {E G H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    {Z : ℂ → E} {F : E → G} (A : G →L[ℂ] H)
    (hZ : AnalyticAt ℂ Z 0) (hF : AnalyticAt ℂ F (Z 0))
    (hst : (fun t ↦ A (F (Z t))) =ᶠ[𝓝 0] fun _ ↦ 0) :
    let ℓ := deriv Z 0
    A (fderiv ℂ F (Z 0) ℓ)=0 ∧
      A (fderiv ℂ (fderiv ℂ F) (Z 0) ℓ ℓ+fderiv ℂ F (Z 0) (deriv (deriv Z) 0))=0 := by
  intro ℓ
  let T (t : ℂ) := A (fderiv ℂ F (Z t) (deriv Z t))
  have hz : T =ᶠ[𝓝 0] fun _ ↦ 0 := by
    filter_upwards [hZ.eventually_analyticAt,hZ.continuousAt.tendsto.eventually hF.eventually_analyticAt,
      hst.eventuallyEq_nhds] with z hza hfa hz
    have hd := A.hasFDerivAt.comp_hasDerivAt z (hfa.differentiableAt.hasFDerivAt.comp_hasDerivAt z
      hza.differentiableAt.hasDerivAt)
    have h := hz.deriv_eq
    change deriv (fun z ↦ A (F (Z z))) z=deriv (fun _ : ℂ ↦ (0:H)) z at h
    change HasDerivAt (fun z ↦ A (F (Z z))) (T z) z at hd
    exact hd.deriv.symm.trans (h.trans (deriv_const z (0:H)))
  refine ⟨hz.eq_of_nhds,?_⟩
  have hD := hF.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hZ.differentiableAt.hasDerivAt
  have h₂ := A.hasFDerivAt.comp_hasDerivAt 0 (hD.clm_apply hZ.deriv.differentiableAt.hasDerivAt)
  have he := hz.deriv_eq
  change deriv T 0=deriv (fun _ : ℂ ↦ (0:H)) 0 at he
  rw [deriv_const'] at he
  exact h₂.deriv.symm.trans he

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
