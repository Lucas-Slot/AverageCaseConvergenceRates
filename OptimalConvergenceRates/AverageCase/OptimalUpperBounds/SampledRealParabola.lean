import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledParabolaTensors
import Mathlib.Analysis.Analytic.OfScalars

/-! The hard stationary parabola is real on the physical real line.
This permits its exact tensor equations to be tested on real Gaussian
Taylor coordinates. -/

noncomputable section

open Set Metric Filter Complex
open scoped Topology
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem real_curve_coefficients {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] {g : ℂ → E} {s : FormalMultilinearSeries ℂ ℂ E}
    (hs : HasFPowerSeriesAt g s 0) (L : E →L[ℝ] ℝ)
    (hr : (fun x : ℝ ↦ L (g x)) =ᶠ[𝓝 0] fun _ ↦ 0) (k : ℕ) : L (s.coeff k)=0 := by
  let c (i : ℕ) := L (s.coeff i)
  have he : HasFPowerSeriesAt (fun x : ℝ ↦ L (g x)) (FormalMultilinearSeries.ofScalars ℝ c) 0 := by
    apply hasFPowerSeriesAt_iff.mpr
    have hc : Tendsto (fun x : ℝ ↦ (x:ℂ)) (𝓝 0) (𝓝 0) := by
      simpa only [Complex.ofReal_zero] using (Complex.continuous_ofReal.continuousAt (x := 0)).tendsto
    filter_upwards [hc.eventually (hasFPowerSeriesAt_iff.mp hs)] with x hx
    simp only [zero_add] at hx ⊢
    have H := L.hasSum hx
    simp only [FormalMultilinearSeries.coeff_ofScalars,c,←map_smul]
    convert H using 2 with i
    rw [←Complex.ofReal_pow]
    exact congrArg L (IsScalarTower.algebraMap_smul ℂ (x^i) (s.coeff i)).symm
  have H := congrArg (fun p : FormalMultilinearSeries ℝ ℝ ℝ ↦ p.coeff k) (he.eq_zero_of_eventually hr)
  change (FormalMultilinearSeries.ofScalars ℝ c).coeff k=(0 : FormalMultilinearSeries ℝ ℝ ℝ).coeff k at H
  rw [FormalMultilinearSeries.coeff_ofScalars] at H
  exact H

theorem sampled_real_parabola_coefficients {h d : ℕ} {a δ c B R t H J M Q V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
    {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
    (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
    (ht : 0 < t) (u : Fin 2 → ℝ) {s : FormalMultilinearSeries ℂ ℂ (Fin (1+h) → ℂ)}
    (hs : HasFPowerSeriesAt (S.G ∘ physicalSoftLine u) s 0) (k : ℕ) (i : Fin (1+h)) :
    (s.coeff k i).im=0 := by
  let L := Complex.imCLM.comp ((ContinuousLinearMap.proj i : (Fin (1+h) → ℂ) →L[ℂ] ℂ).restrictScalars ℝ)
  apply real_curve_coefficients hs L _ k
  have hc : ContinuousAt (fun x : ℝ ↦ x • u) 0 := (continuous_id.smul continuous_const).continuousAt
  have hz : (0:ℝ) • u ∈ ball 0 t := by simpa using mem_ball_self (x := (0 : Fin 2 → ℝ)) ht
  filter_upwards [hc.eventually_mem (isOpen_ball.mem_nhds hz)] with x hx
  have he : physicalSoftLine u x=realSlice (x • u) := by ext j; simp [physicalSoftLine,realSlice,smul_eq_mul]
  change (S.G (physicalSoftLine u x) i).im=0
  rw [he]
  exact S.graph_real _ (mem_ball_zero_iff.mp hx) i

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
