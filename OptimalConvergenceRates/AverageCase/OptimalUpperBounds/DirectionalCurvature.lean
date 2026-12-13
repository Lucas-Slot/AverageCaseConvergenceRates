import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.DiskReflection
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PositiveTaylorTest
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! Identification of a positive real directional Taylor coefficient with the
full complex vertical Hessian required by stationary splitting. -/

noncomputable section

open Set Metric Complex Filter
open scoped ComplexConjugate Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem diskReflect_deriv_eq {f : ℂ → ℂ} {R : ℝ} (hf : AnalyticOnNhd ℂ f (ball 0 R))
    (he : EqOn (diskReflect f) f (ball 0 R)) :
    EqOn (diskReflect (deriv f)) (deriv f) (ball 0 R) := by
  intro z hz
  have hc : conj z ∈ ball 0 R := by simpa [mem_ball_zero_iff] using hz
  have hh := (hf _ hc).differentiableAt.hasDerivAt.conj_conj
  rw [conj_conj] at hh
  have hnear : diskReflect f =ᶠ[𝓝 z] f := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw using he hw
  exact hh.deriv.symm.trans hnear.deriv_eq

theorem real_diameter_second {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (ball 0 R)) (hn : NonnegativeDiameter f R) :
    (deriv (deriv f) 0).im = 0 := by
  have hh := diskReflect_deriv_eq (fun z hz ↦ (hf z hz).deriv)
    (diskReflect_deriv_eq hf (diskReflect_eq hR hf hn)) (mem_ball_self hR)
  change conj (deriv (deriv f) (conj 0)) = deriv (deriv f) 0 at hh
  rw [map_zero] at hh
  have H := congrArg Complex.im hh
  simpa only [conj_im, neg_eq_self] using H

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem directional_complex_second {f : E → ℂ} {p : FormalMultilinearSeries ℂ E ℂ}
    (hp : HasFPowerSeriesAt f p 0) (v : E) :
    deriv (deriv (fun z : ℂ ↦ f (z • v))) 0 = 2*p 2 (fun _ ↦ v) := by
  let L : ℂ →L[ℂ] E := (ContinuousLinearMap.id ℂ ℂ).smulRight v
  have h₀ : HasFPowerSeriesAt f p (L 0) := by simpa using hp
  obtain ⟨R,H⟩ := h₀.compContinuousLinearMap (u := L)
  have he := H.factorial_smul (1:ℂ) 2
  rw [← iteratedDeriv_eq_iteratedFDeriv] at he
  have H : deriv (deriv (fun z : ℂ ↦ f (z • v))) 0 = 2*(p.compContinuousLinearMap L).coeff 2 := by
    simpa [L,iteratedDeriv_succ,Nat.factorial_succ,nsmul_eq_mul,Function.comp_def] using he.symm
  rw [H]
  congr 1
  change p 2 (fun _ ↦ (1:ℂ) • v) = p 2 (fun _ ↦ v)
  simp

theorem directional_real_curvature {f : E → ℂ} {p : FormalMultilinearSeries ℂ E ℂ}
    (hp : HasFPowerSeriesAt f p 0) (v : E) {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ (fun z : ℂ ↦ f (z • v)) (ball 0 R))
    (hn : NonnegativeDiameter (fun z : ℂ ↦ f (z • v)) R) :
    deriv (deriv (fun z : ℂ ↦ f (z • v))) 0 = ((2*directionalCoeff p v 2 : ℝ):ℂ) := by
  apply Complex.ext
  · rw [directional_complex_second hp v]
    simp [directionalCoeff]
  · simpa only [ofReal_im] using real_diameter_second hR hf hn

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
