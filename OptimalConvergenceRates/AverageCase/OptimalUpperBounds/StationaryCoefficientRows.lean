import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ParameterJetDerivative
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StationaryParameterVariation

/-! A true jet row of a stationary family affine in its coefficients.
At a fixed spatial center its coefficient derivative is the spatial
derivative of the corresponding physical impulse along the hard graph. -/

noncomputable section
open Set Filter Complex Finset
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def coefficientObjective {X : Type*} {m k : ℕ} (f : X × (Fin k → ℂ) → ℂ)
    (q : Fin m → X × (Fin k → ℂ) → ℂ) (u : ((Fin m → ℂ) × X) × (Fin k → ℂ)) : ℂ :=
  f (u.1.2,u.2) + ∑ i, u.1.1 i*q i (u.1.2,u.2)

theorem coefficient_objective_partial {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {m k : ℕ} (f : X × (Fin k → ℂ) → ℂ) (q : Fin m → X × (Fin k → ℂ) → ℂ)
    (p : Fin m → ℂ) (x : X) (w : Fin k → ℂ) (i : Fin m)
    (hf : DifferentiableAt ℂ (coefficientObjective f q) ((p,x),w)) :
    fderiv ℂ (coefficientObjective f q) ((p,x),w) ((Pi.single i 1,0),0) = q i (x,w) := by
  let L : (Fin m → ℂ) →L[ℂ] ℂ := ∑ j, q j (x,w) • ContinuousLinearMap.proj j
  have he (b : Fin m → ℂ) : coefficientObjective f q ((b,x),w) = f (x,w)+L b := by
    simp [coefficientObjective,L,ContinuousLinearMap.sum_apply,mul_comm,smul_eq_mul]
  have hin : HasFDerivAt (fun b : Fin m → ℂ ↦ ((b,x),w))
      ((ContinuousLinearMap.inl ℂ (Fin m → ℂ) X).prod 0) p :=
    ((hasFDerivAt_id p).prodMk (hasFDerivAt_const x p)).prodMk (hasFDerivAt_const w p)
  have h₁ := hf.hasFDerivAt.comp (f := fun b : Fin m → ℂ ↦ ((b,x),w)) p hin
  have h₂ : HasFDerivAt (fun b ↦ coefficientObjective f q ((b,x),w)) L p := by
    simp_rw [he]
    exact L.hasFDerivAt.const_add _
  have h := DFunLike.congr_fun (h₁.unique h₂) (Pi.single i 1)
  change fderiv ℂ (coefficientObjective f q) ((p,x),w) ((Pi.single i 1,0),0) = L (Pi.single i 1) at h
  simpa [L,ContinuousLinearMap.sum_apply,Pi.single_apply,smul_eq_mul,mul_ite] using h

theorem stationary_coefficient_row {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {m k : ℕ} (f : X × (Fin k → ℂ) → ℂ) (q : Fin m → X × (Fin k → ℂ) → ℂ)
    (G : (Fin m → ℂ) × X → (Fin k → ℂ)) (p : Fin m → ℂ) (x : X)
    (hf : AnalyticAt ℂ (coefficientObjective f q) ((p,x),G (p,x)))
    (hG : AnalyticAt ℂ G (p,x))
    (hs : ∀ᶠ z in 𝓝 x, fiberGradient (coefficientObjective f q) ((p,z),G (p,z)) = 0)
    {j : ℕ} (v : Fin j → X) (i : Fin m) :
    let b (u : (Fin m → ℂ) × X) := coefficientObjective f q (u,G u)
    fderiv ℂ (fun a ↦ iteratedFDeriv ℂ j (fun z ↦ b (a,z)) x v) p (Pi.single i 1) =
      iteratedFDeriv ℂ j (fun z ↦ q i (z,G (p,z))) x v := by
  intro b
  have hb : AnalyticAt ℂ b (p,x) := hf.comp (f := fun u ↦ (u,G u)) (analyticAt_id.prod hG)
  rw [parameter_jet_derivative hb v (Pi.single i 1)]
  have he : (fun z ↦ fderiv ℂ b (p,z) (Pi.single i 1,0)) =ᶠ[𝓝 x] fun z ↦ q i (z,G (p,z)) := by
    have Hz : ContinuousAt (fun y : X ↦ (p,y)) x := (continuous_const.prodMk continuous_id).continuousAt
    have Hw := (isOpen_analyticAt ℂ G).mem_nhds hG
    have Hf := (isOpen_analyticAt ℂ (coefficientObjective f q)).mem_nhds hf
    have Hpair := continuousAt_id.prodMk hG.continuousAt
    filter_upwards [hs,Hz Hw,Hz (Hpair Hf)] with z hstat hga hfa
    have H := stationary_trace_hasFDerivAt (coefficientObjective f q) G (p,z)
      (show AnalyticAt ℂ _ _ from hfa).differentiableAt (show AnalyticAt ℂ G (p,z) from hga).differentiableAt hstat
    rw [show fderiv ℂ b (p,z) = _ from H.fderiv]
    exact coefficient_objective_partial f q p z _ i (show AnalyticAt ℂ _ _ from hfa).differentiableAt
  exact DFunLike.congr_fun ((he.iteratedFDeriv (𝕜 := ℂ) j).eq_of_nhds) v

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
