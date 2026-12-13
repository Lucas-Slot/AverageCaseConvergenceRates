import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedQuarticFamily
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellQuartic
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.BinaryQuarticModels

/-! A fixed real change of signed chart takes a positive definite square model
to the round quartic, and takes a whole neighborhood into the round coefficient test. -/

noncomputable section

open Set Metric Polynomial Matrix
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def roundQuarticCoefficients : Fin 5 → ℝ := ![1/4,0,1/2,0,1/4]

theorem roundQuarticCoefficients_polynomial :
    binaryQuarticPolynomial roundQuarticCoefficients = roundQuarticRow := by
  simp [roundQuarticCoefficients,binaryQuarticPolynomial,roundQuarticRow]

theorem shearBinQuartic_comp (q : Fin 5 → ℝ) {A j B k : ℝ} (hA : 0 < A) (hj : 0 < j)
    (hB : 0 < B) (hk : 0 < k) (e s : ℝ) :
    shearBinQuartic (shearBinQuartic q A j e) B k s =
      shearBinQuartic q (A*B) (j*k) (e+j*s) := by
  apply binaryQuarticValue_ext
  intro x y
  rw [shearBinQuartic_value _ hB hk,shearBinQuartic_value _ hA hj,
    shearBinQuartic_value _ (mul_pos hA hB) (mul_pos hj hk)]
  rw [show j*(k*x+s*y)+e*y = j*k*x+(e+j*s)*y by ring]
  ring

theorem round_quartic_model_change {q : Fin 5 → ℝ} {b c : ℝ} (hq : 0 < q 0) (hc : 0 < c)
    (h : ∀ x y, binaryQuarticValue q x y = q 0*((x+b*y)^2+(c*y)^2)^2) :
    shearBinQuartic q (4*q 0) c (-b) = roundQuarticCoefficients := by
  apply binaryQuarticValue_ext
  intro x y
  rw [shearBinQuartic_value _ (by positivity) hc,h]
  norm_num [roundQuarticCoefficients,binaryQuarticValue]
  field_simp <;> ring

theorem round_quartic_model_neighborhood {q : Fin 5 → ℝ} {b c : ℝ}
    (hq : 0 < q 0) (hc : 0 < c)
    (hs : ∀ x y, binaryQuarticValue q x y = q 0*((x+b*y)^2+(c*y)^2)^2) {ε : ℝ} (hε : 0 < ε) :
    ∃ R > 0, ∀ v : Fin 5 → ℝ, ‖v-q‖ < R →
      ‖shearBinQuartic v (4*q 0) c (-b)-roundQuarticCoefficients‖ < ε := by
  have H : Continuous (fun v : Fin 5 → ℝ ↦ shearBinQuartic v (4*q 0) c (-b)) := by
    apply continuous_pi
    intro i
    fin_cases i <;> unfold shearBinQuartic quarticShear <;> simp [binaryQuarticValue] <;> fun_prop
  obtain ⟨R,hR,HR⟩ := Metric.continuousAt_iff.mp (H.continuousAt (x := q)) ε hε
  refine ⟨R,hR,fun v hv ↦ ?_⟩
  have hh := HR (x := v) (by simpa only [dist_eq_norm] using hv)
  simpa only [dist_eq_norm,round_quartic_model_change hq hc hs] using hh

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
