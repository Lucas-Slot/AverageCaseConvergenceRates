import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import OptimalConvergenceRates.AverageCase.UpperBounds.RationalChartHessian
import OptimalConvergenceRates.AverageCase.UpperBounds.ScalarShift

/-!
# Coordinate matrix of the chart Hessian

The chart Hessian is the second derivative of the scalar chart evaluation.  This file records
that its matrix in the standard coordinate basis is real symmetric, and identifies matrix
multiplication, determinant, and the small-stretch event with their operator versions.
-/

open Matrix

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan

/-- Matrix of the chart Hessian in the standard coordinate basis. -/
def chartHessianMatrix {d D : ℕ} (sign : ℝ) (G : Form (d + 1) D)
    (u : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.toMatrix' (chartHessian sign G u).toLinearMap

@[simp]
theorem chartHessianMatrix_apply {d D : ℕ} (sign : ℝ)
    (G : Form (d + 1) D) (u : Fin d → ℝ) (i j : Fin d) :
    chartHessianMatrix sign G u i j =
      chartHessian sign G u (Pi.single j 1) i := by
  simp [chartHessianMatrix, LinearMap.toMatrix'_apply]

@[simp]
theorem chartHessianMatrix_mulVec {d D : ℕ} (sign : ℝ)
    (G : Form (d + 1) D) (u v : Fin d → ℝ) :
    (chartHessianMatrix sign G u).mulVec v = chartHessian sign G u v := by
  change LinearMap.toMatrix' (chartHessian sign G u).toLinearMap *ᵥ v = _
  exact LinearMap.toMatrix'_mulVec _ _

theorem chartHessianMatrix_det {d D : ℕ} (sign : ℝ)
    (G : Form (d + 1) D) (u : Fin d → ℝ) :
    (chartHessianMatrix sign G u).det =
      LinearMap.det (chartHessian sign G u).toLinearMap := by
  exact LinearMap.det_toMatrix' (chartHessian sign G u).toLinearMap

theorem contDiff_chartEvaluation {d D : ℕ} (sign : ℝ) (G : Form (d + 1) D) :
    ContDiff ℝ 2 (chartEvaluation sign G) := by
  unfold chartEvaluation
  exact (QuarticConvergence.mvPolynomial_eval_contDiff G.toMvPolynomial 2).comp
    ((contDiff_stereographic sign).of_le (by simp))

theorem fderiv_chartEvaluation {d D : ℕ} (sign : ℝ) (G : Form (d + 1) D)
    (u : Fin d → ℝ) :
    fderiv ℝ (chartEvaluation sign G) u = chartEvaluationDifferential sign G u :=
  (hasFDerivAt_chartEvaluation sign G u).fderiv

theorem fderiv_chartGradient {d D : ℕ} (sign : ℝ) (G : Form (d + 1) D)
    (u : Fin d → ℝ) :
    fderiv ℝ (chartGradient sign G) u = chartHessian sign G u :=
  (hasFDerivAt_chartGradient sign G u).fderiv

/-- The chart Hessian is symmetric because it is the second derivative of the scalar chart
evaluation. -/
theorem chartHessian_apply_comm {d D : ℕ} (sign : ℝ) (G : Form (d + 1) D)
    (u v w : Fin d → ℝ) :
    dot (chartHessian sign G u v) w = dot (chartHessian sign G u w) v := by
  let f := chartEvaluation sign G
  have hsymm : IsSymmSndFDerivAt ℝ f u :=
    (contDiff_chartEvaluation sign G).contDiffAt.isSymmSndFDerivAt (by simp)
  have hcomponent (a : Fin d) :
      (fun x : Fin d → ℝ ↦ chartGradient sign G x a) =
        fun x ↦ fderiv ℝ f x (Pi.single a 1) := by
    funext x
    rw [fderiv_chartEvaluation sign G x, chartEvaluationDifferential_single]
  have hentry (a : Fin d) (x : Fin d → ℝ) :
      chartHessian sign G u x a =
        fderiv ℝ (fderiv ℝ f) u x (Pi.single a 1) := by
    have hactual : HasFDerivAt (fun y : Fin d → ℝ ↦ chartGradient sign G y a)
        ((ContinuousLinearMap.proj a).comp (chartHessian sign G u)) u := by
      exact (hasFDerivAt_apply a (chartGradient sign G u)).comp u
        (hasFDerivAt_chartGradient sign G u)
    have hrewrite := congrArg
      (fun g : (Fin d → ℝ) → ℝ ↦ fderiv ℝ g u) (hcomponent a)
    rw [hactual.fderiv] at hrewrite
    have happ := congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℝ ↦ L x) hrewrite
    have hc : DifferentiableAt ℝ (fderiv ℝ f) u :=
      ((contDiff_chartEvaluation sign G).fderiv_right (m := 1) (by norm_num)).differentiable
        (by norm_num) u
    have hconst : DifferentiableAt ℝ (fun _ : Fin d → ℝ ↦ (Pi.single a (1 : ℝ) : Fin d → ℝ)) u := by
      fun_prop
    rw [fderiv_clm_apply hc hconst] at happ
    simpa using happ
  have hexpand (L : (Fin d → ℝ) →L[ℝ] ℝ) (x : Fin d → ℝ) :
      L x = ∑ a, L (Pi.single a (1 : ℝ)) * x a := by
    rw [congrArg L (pi_eq_sum_univ' x), map_sum]
    apply Finset.sum_congr rfl
    intro a _
    simp [mul_comm]
  unfold dot
  simp_rw [hentry]
  have hs := hsymm.eq v w
  rw [hexpand _ w, hexpand _ v] at hs
  simpa [mul_comm] using hs


theorem chartHessianMatrix_isHermitian {d D : ℕ} (sign : ℝ)
    (G : Form (d + 1) D) (u : Fin d → ℝ) :
    (chartHessianMatrix sign G u).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [chartHessianMatrix_apply, starRingEnd_apply, star_id_of_comm]
  have h := chartHessian_apply_comm sign G u (Pi.single i 1) (Pi.single j 1)
  unfold dot at h
  rw [Finset.sum_eq_single j, Finset.sum_eq_single i] at h
  · simpa using h
  · intro b _ hbj
    simp [Pi.single_apply, Ne.symm hbj]
  · simp
  · intro b _ hbi
    simp [Pi.single_apply, Ne.symm hbi]
  · simp

theorem chartMinStretch_small_implies_matrix {d D : ℕ} (sign : ℝ)
    (hd : 0 < d) (G : Form (d + 1) D) (u : Fin d → ℝ) {r : ℝ}
    (h : chartMinStretch sign G u < r) :
    HasSmallStretch (chartHessianMatrix sign G u) r := by
  unfold chartMinStretch leastStretch at h
  have hne : ((fun v : Fin d → ℝ ↦ euclideanNorm (chartHessian sign G u v)) ''
      euclideanUnitSphere d).Nonempty := by
    let i : Fin d := ⟨0, hd⟩
    refine ⟨euclideanNorm (chartHessian sign G u (Pi.single i (1 : ℝ) : Fin d → ℝ)),
      (Pi.single i (1 : ℝ) : Fin d → ℝ), ?_, rfl⟩
    change Real.sqrt (∑ j, (Pi.single i (1 : ℝ) : Fin d → ℝ) j ^ 2) = 1
    rw [Fintype.sum_eq_single i]
    · norm_num
    · intro b hbi
      simp [Pi.single_apply, hbi, Ne.symm hbi]
  obtain ⟨_, ⟨w, hwunit, rfl⟩, hwlt⟩ := exists_lt_of_csInf_lt hne h
  exact ⟨w, hwunit, (by simpa using hwlt.le)⟩

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
