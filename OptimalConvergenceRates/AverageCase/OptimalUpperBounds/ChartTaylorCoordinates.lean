import OptimalConvergenceRates.AverageCase.Kostlan.ProjectivePartialCoordinates
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ProjectiveCharts
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The rational Taylor law applies to the actual objective in the projective chart. -/

noncomputable section

open Finset MvPolynomial
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem affineProjectiveValue_sum {n d : ℕ} (G : Form (n+1) (2*d)) (v : Fin n → ℝ) :
    affineProjectiveValue G v = (∑ a, G a * ∏ i : Fin n, v i^(a.val i.castSucc).val) /
      (1+∑ i, v i^2)^d := by
  unfold affineProjectiveValue
  congr 1
  change eval v (∑ a, monomial (tangentExponent a) (G a)) = _
  rw [map_sum]
  apply sum_congr rfl
  intro a _
  rw [eval_monomial,Finsupp.prod_fintype]
  · simp
  · simp

theorem projectiveValue_ofReal {n d : ℕ} (G : Form (n+1) (2*d)) (x : Fin n → ℝ) :
    projectiveValue G (fun i ↦ (x i : ℂ)) = (affineProjectiveValue G x : ℂ) := by
  simp [projectiveValue,chartNumerator,chartDenominator,affineProjectiveValue_sum]

theorem contDiff_affineProjectiveValue {n d : ℕ} (G : Form (n+1) (2*d)) :
    ContDiff ℝ ⊤ (affineProjectiveValue G) := by
  simp_rw [funext (affineProjectiveValue_sum G)]
  apply ContDiff.div
  · fun_prop
  · fun_prop
  · intro x
    positivity

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
