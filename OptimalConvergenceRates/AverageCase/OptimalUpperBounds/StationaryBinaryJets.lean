import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.BinaryJetResponses
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StationaryCoefficientRows

/-! The real Jacobian of the twelve actual stationary Taylor coefficients.
Both the parameter and the spatial derivative use the complex stationary
graph, then restrict to the original real form coordinates. -/

noncomputable section
open Set Metric Complex Filter
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def stationaryBinaryJets {k : ℕ} (f : (Fin 2 → ℂ) × (Fin k → ℂ) → ℂ)
    (q : Fin 12 → (Fin 2 → ℂ) × (Fin k → ℂ) → ℂ)
    (G : (Fin 12 → ℂ) × (Fin 2 → ℂ) → (Fin k → ℂ))
    (x : Fin 2 → ℝ) (p : Fin 12 → ℝ) (i : Fin 12) : ℝ :=
  (binaryComplexRow i (fun z ↦ coefficientObjective f q ((realSlice p,z),G (realSlice p,z)))
    (realSlice x)).re

theorem stationary_binary_row {k : ℕ} (f : (Fin 2 → ℂ) × (Fin k → ℂ) → ℂ)
    (q : Fin 12 → (Fin 2 → ℂ) × (Fin k → ℂ) → ℂ)
    (G : (Fin 12 → ℂ) × (Fin 2 → ℂ) → (Fin k → ℂ))
    (x : Fin 2 → ℝ) (p : Fin 12 → ℝ) (i : Fin 12)
    (hf : AnalyticAt ℂ (coefficientObjective f q) ((realSlice p,realSlice x),G (realSlice p,realSlice x)))
    (hG : AnalyticAt ℂ G (realSlice p,realSlice x))
    (hs : ∀ᶠ z in 𝓝 (realSlice x), fiberGradient (coefficientObjective f q) ((realSlice p,z),G (realSlice p,z)) = 0) :
    let F (a : Fin 12 → ℝ) := stationaryBinaryJets f q G x a i
    DifferentiableAt ℝ F p ∧ ∀ j : Fin 12, fderiv ℝ F p (Pi.single j 1) =
      (binaryComplexRow i (fun z ↦ q j (z,G (realSlice p,z))) (realSlice x)).re := by
  intro F
  let l := binaryJetAxes i
  let v (k' : Fin l.length) := realSlice (Pi.single (l.get k') (1 : ℝ))
  let D := binaryJetFactorial i
  let b (u : (Fin 12 → ℂ) × (Fin 2 → ℂ)) := coefficientObjective f q (u,G u)
  let Z (a : Fin 12 → ℂ) := iteratedFDeriv ℂ l.length (fun z ↦ b (a,z)) (realSlice x) v
  have hb : AnalyticAt ℂ b (realSlice p,realSlice x) :=
    hf.comp (f := fun u ↦ (u,G u)) (analyticAt_id.prod hG)
  have hZ : DifferentiableAt ℂ Z (realSlice p) := parameter_jet_differentiable hb v
  have hd := (hZ.hasFDerivAt.restrictScalars ℝ).comp p (realSliceMap 12).hasFDerivAt
  have hdr := (reCLM.hasFDerivAt.comp p hd).const_mul D⁻¹
  have he : F = fun a ↦ D⁻¹*(Z (realSlice a)).re := by
    funext a
    change (_/(D : ℂ)).re = _
    rw [Complex.div_ofReal_re,div_eq_inv_mul]
  rw [he]
  refine ⟨hdr.differentiableAt,?_⟩
  intro j
  have hj := stationary_coefficient_row f q G (realSlice p) (realSlice x) hf hG hs v j
  have hv : realSlice (Pi.single j (1 : ℝ)) = Pi.single j (1 : ℂ) := by
    ext1 m
    by_cases hm : m=j <;> simp [realSlice,Pi.single_apply,hm]
  rw [show fderiv ℝ (fun a ↦ D⁻¹*(Z (realSlice a)).re) p = _ from hdr.fderiv]
  change D⁻¹*(fderiv ℂ Z (realSlice p) (realSlice (Pi.single j (1:ℝ)))).re = (_/(D:ℂ)).re
  rw [hv,show fderiv ℂ Z (realSlice p) (Pi.single j 1) = _ from hj,Complex.div_ofReal_re,div_eq_inv_mul]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
