import OptimalConvergenceRates.AverageCase.UpperBounds.ChartHighOrderSmoothness
import OptimalConvergenceRates.AverageCase.UpperBounds.ChartTaylorOperator
import OptimalConvergenceRates.QuarticConvergence.Sphere.Analysis.ParametricIntegralJetBounds

/-!
# High-order regularity of the integral Taylor matrix

Each matrix entry is a fixed compact parameter integral of the chart Hessian. This module
makes that scalar representation explicit and proves finite-order smoothness in the
displacement variable.
-/

open Finset Matrix Set MeasureTheory
open scoped BigOperators Interval

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

open Kostlan

/-- A Taylor-matrix entry is the scalar integral of the corresponding Hessian entry. -/
theorem chartTaylorMatrix_apply_eq_integral {d D : ℕ}
    (sign : ℝ) (G : Form (d + 1) D) (u z : Fin d → ℝ) (i j : Fin d) :
    chartTaylorMatrix sign G u z i j =
      ∫ s in Icc (0 : ℝ) 1,
        (1 - s) * chartHessian sign G (u + s • z) (Pi.single j 1) i := by
  rw [chartTaylorMatrix_apply, chartTaylorOperator_apply]
  have hint : IntegrableOn
      (fun s : ℝ ↦
        (1 - s) • chartHessian sign G (u + s • z) (Pi.single j 1))
      (Icc (0 : ℝ) 1) := by
    have hcont : Continuous
        (fun s : ℝ ↦
          (1 - s) • chartHessian sign G (u + s • z) (Pi.single j 1)) := by
      exact (continuous_chartTaylorOperatorIntegrand sign G u z).clm_apply
        continuous_const
    exact hcont.continuousOn.integrableOn_compact isCompact_Icc
  let evalI : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  simpa [evalI, smul_eq_mul] using (evalI.integral_comp_comm hint).symm

/-- Every entry of the Taylor matrix is smooth to any prescribed finite order in the
displacement variable. -/
theorem contDiff_chartTaylorMatrix_entry_order {d D : ℕ}
    (sign : ℝ) (G : Form (d + 1) D) (u : Fin d → ℝ)
    (i j : Fin d) (q : ℕ) :
    ContDiff ℝ q (fun z : Fin d → ℝ ↦ chartTaylorMatrix sign G u z i j) := by
  let g : ((Fin d → ℝ) × ℝ) → ℝ := fun p ↦
    (1 - p.2) *
      chartHessian sign G (u + p.2 • p.1) (Pi.single j 1) i
  have hline : ContDiff ℝ q
      (fun p : (Fin d → ℝ) × ℝ ↦ u + p.2 • p.1) := by fun_prop
  have hH : ContDiff ℝ q
      (fun p : (Fin d → ℝ) × ℝ ↦
        chartHessian sign G (u + p.2 • p.1)) :=
    (contDiff_chartHessian_fixed_order sign G q).comp hline
  have happ : ContDiff ℝ q
      (fun p : (Fin d → ℝ) × ℝ ↦
        chartHessian sign G (u + p.2 • p.1) (Pi.single j 1)) :=
    hH.clm_apply contDiff_const
  have hcoord : ContDiff ℝ q
      (fun p : (Fin d → ℝ) × ℝ ↦
        chartHessian sign G (u + p.2 • p.1) (Pi.single j 1) i) :=
    (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i).comp happ
  have hg : ContDiff ℝ q g := by
    exact (by fun_prop : ContDiff ℝ q (fun p : (Fin d → ℝ) × ℝ ↦ 1 - p.2)).mul
      hcoord
  have hint := QuarticConvergence.contDiff_setIntegral_Icc q hg
  simpa only [g, chartTaylorMatrix_apply_eq_integral] using hint

/-- Coordinatewise order-twenty-four regularity required by the scalar factor recursion. -/
theorem contDiff_chartTaylorMatrix_entry_twentyFour {d D : ℕ}
    (sign : ℝ) (G : Form (d + 1) D) (u : Fin d → ℝ) (i j : Fin d) :
    ContDiff ℝ 24 (fun z : Fin d → ℝ ↦ chartTaylorMatrix sign G u z i j) :=
  contDiff_chartTaylorMatrix_entry_order sign G u i j 24

end OptimalConvergenceRates.AverageCase.UpperBounds
