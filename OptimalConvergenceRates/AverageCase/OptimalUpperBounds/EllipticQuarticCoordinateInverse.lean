import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellChartVolume
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The radial amplitude, shear, vertical scale and two fourth harmonics are
analytic local coordinates for every quartic sufficiently close to the round one. -/

noncomputable section

open Set Metric Filter
open scoped ContDiff Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def ellipticQuarticChart (w : Fin 5 → ℝ) : Fin 5 → ℝ :=
  let s := w 1
  let d := w 2
  let A := w 0+w 3
  let B := 4*w 4
  let C := 2*w 0-6*w 3
  ![A,4*A*s+B*d,6*A*s^2+3*B*s*d+C*d^2,
    4*A*s^3+3*B*s^2*d+2*C*s*d^2-B*d^3,A*s^4+B*s^3*d+C*s^2*d^2-B*s*d^3+A*d^4]

theorem ellipticNonlinearJetChart_quartic (w : Fin 12 → ℝ) (i : Fin 5) :
    ellipticNonlinearJetChart w ⟨7+i.val,by omega⟩ =
      ellipticQuarticChart (fun j ↦ w ⟨j.val,by omega⟩) i := by
  fin_cases i <;> rfl

def ellipticRoundParameters : Fin 5 → ℝ := ![1/4,0,1,0,0]

theorem ellipticQuarticChart_round :
    ellipticQuarticChart ellipticRoundParameters = ![1/4,0,1/2,0,1/4] := by
  ext i; fin_cases i <;> norm_num [ellipticQuarticChart,ellipticRoundParameters]

theorem ellipticQuarticChart_contDiff : ContDiff ℝ ω ellipticQuarticChart := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [ellipticQuarticChart] <;> fun_prop

set_option maxHeartbeats 800000 in
private theorem round_derivative (v : Fin 5 → ℝ) :
    fderiv ℝ ellipticQuarticChart ellipticRoundParameters v =
      ![v 0+v 3,v 1+4*v 4,2*v 0-6*v 3+v 2,v 1-4*v 4,v 0+v 3+v 2] := by
  let base := ellipticRoundParameters
  have hd : Differentiable ℝ ellipticQuarticChart := ellipticQuarticChart_contDiff.differentiable (by simp)
  have hc : Differentiable ℝ (fun t : ℝ ↦ ellipticQuarticChart (base+t • v)) :=
    hd.comp (by fun_prop)
  have he := (hd (base+(0:ℝ) • v)).deriv_comp_add_smul (x:=base) (y:=v) (t:=0)
  rw [zero_smul,add_zero] at he
  ext i
  have hi := (hasDerivAt_pi.mp (hc 0).hasDerivAt i).deriv
  rw [he] at hi
  rw [←hi]
  fin_cases i <;>
    simp (disch := fun_prop) [ellipticQuarticChart,base,ellipticRoundParameters,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,deriv_fun_add,deriv_fun_sub,deriv_fun_mul,deriv_fun_pow,deriv_id''] <;> ring

theorem elliptic_quartic_coordinate_inverse :
    ∃ ε > 0, ∃ g : (Fin 5 → ℝ) → Fin 5 → ℝ,
      g (ellipticQuarticChart ellipticRoundParameters) = ellipticRoundParameters ∧
      AnalyticOnNhd ℝ g (ball (ellipticQuarticChart ellipticRoundParameters) ε) ∧
      ∀ q ∈ ball (ellipticQuarticChart ellipticRoundParameters) ε, ellipticQuarticChart (g q) = q := by
  let f := ellipticQuarticChart
  let x := ellipticRoundParameters
  let D := fderiv ℝ f x
  have hD : Function.Injective D := (LinearMap.ker_eq_bot.mp ?_)
  case refine_1 =>
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    have H : fderiv ℝ ellipticQuarticChart ellipticRoundParameters v=0 := hv
    rw [round_derivative] at H
    have comp (i : Fin 5) := congrFun H i
    have h₀ : v 0+v 3=0 := comp 0
    have h₁ : v 1+4*v 4=0 := comp 1
    have h₂ : 2*v 0-6*v 3+v 2=0 := comp 2
    have h₃ : v 1-4*v 4=0 := comp 3
    have h₄ : v 0+v 3+v 2=0 := comp 4
    ext i; fin_cases i
    · change v 0=0; linarith only [h₀,h₁,h₂,h₃,h₄]
    · change v 1=0; linarith only [h₀,h₁,h₂,h₃,h₄]
    · change v 2=0; linarith only [h₀,h₁,h₂,h₃,h₄]
    · change v 3=0; linarith only [h₀,h₁,h₂,h₃,h₄]
    · change v 4=0; linarith only [h₀,h₁,h₂,h₃,h₄]
  let e := (LinearEquiv.ofBijective D.toLinearMap ⟨hD,LinearMap.injective_iff_surjective.mp hD⟩).toContinuousLinearEquiv
  have hf : ContDiffAt ℝ ω f x := ellipticQuarticChart_contDiff.contDiffAt
  have hω : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hf' : HasFDerivAt f (e : (Fin 5 → ℝ) →L[ℝ] (Fin 5 → ℝ)) x :=
    (hf.differentiableAt hω).hasFDerivAt
  let p := hf.toOpenPartialHomeomorph f hf' hω
  let g := hf.localInverse hf' hω
  have hx : x ∈ p.source := hf.mem_toOpenPartialHomeomorph_source hf' hω
  have hg : AnalyticAt ℝ g (f x) := (hf.to_localInverse hf' hω).analyticAt
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (p.open_target.mem_nhds (p.map_source hx)) ((isOpen_analyticAt ℝ g).mem_nhds hg))
  exact ⟨ε,hε,g,hf.localInverse_apply_image hf' hω,fun q hq ↦ (hsub hq).2,fun q hq ↦ p.right_inv (hsub hq).1⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
