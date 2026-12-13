import OptimalConvergenceRates.AverageCase.UpperBounds.RationalChartHessian

/-!
# High-order smoothness of rational chart data

The detector modules only need two or three derivatives. The local square-factor
construction needs twenty-four derivatives of the integral Taylor matrix. All chart data
are in fact smooth, because the stereographic denominator is everywhere positive.
-/

open Finset
open scoped BigOperators Topology

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

open Kostlan

/-- Evaluation of a fixed form in a stereographic chart is smooth to every finite order. -/
theorem contDiff_chartEvaluation_order {d D : ℕ} (sign : ℝ)
    (G : Form (d + 1) D) (q : ℕ) :
    ContDiff ℝ q (chartEvaluation sign G) := by
  unfold chartEvaluation
  exact (QuarticConvergence.mvPolynomial_eval_contDiff G.toMvPolynomial q).comp
    ((contDiff_stereographic sign).of_le (by simp))

/-- The coefficient-dependent chart gradient is jointly smooth in the coefficients and
chart coordinates. -/
theorem contDiff_chartGradient_order {d D : ℕ} (sign : ℝ) (q : ℕ) :
    ContDiff ℝ q (fun p : Form (d + 1) D × (Fin d → ℝ) ↦
      chartGradient sign p.1 p.2) := by
  rw [contDiff_pi]
  intro a
  unfold chartGradient dot
  apply ContDiff.sum
  intro i _hi
  have hpoint : ContDiff ℝ q
      (fun p : Form (d + 1) D × (Fin d → ℝ) ↦ stereographic sign p.2) :=
    ((contDiff_stereographic sign).of_le (by simp)).comp contDiff_snd
  have hgrad_i : ContDiff ℝ q
      (fun p : Form (d + 1) D × (Fin d → ℝ) ↦
        p.1.ambientGradient (stereographic sign p.2) i) := by
    rw [show (fun p : Form (d + 1) D × (Fin d → ℝ) ↦
        p.1.ambientGradient (stereographic sign p.2) i) =
      (fun p ↦ ∑ b, p.1 b * MvPolynomial.eval (stereographic sign p.2)
        (MvPolynomial.pderiv i (Kostlan.monomial b))) by
          funext p
          simp [Form.ambientGradient, Form.toMvPolynomial]]
    apply ContDiff.sum
    intro b _hb
    have hcoeff : ContDiff ℝ q
        (fun p : Form (d + 1) D × (Fin d → ℝ) ↦ p.1 b) := by fun_prop
    exact hcoeff.mul
      ((QuarticConvergence.mvPolynomial_eval_contDiff
        (MvPolynomial.pderiv i (Kostlan.monomial b)) q).comp hpoint)
  have hdifferential : ContDiff ℝ q
      (fun p : Form (d + 1) D × (Fin d → ℝ) ↦
        stereographicDifferential sign p.2 (Pi.single a 1)) :=
    (((contDiff_stereographicDifferential sign).of_le (by simp)).comp
      contDiff_snd).clm_apply contDiff_const
  exact hgrad_i.mul
    ((contDiff_apply ℝ (fun _ : Fin (d + 1) ↦ ℝ) i).comp hdifferential)

/-- The chart Hessian is jointly smooth in the coefficients and chart coordinates. -/
theorem contDiff_chartHessian_order {d D : ℕ} (sign : ℝ) (q : ℕ) :
    ContDiff ℝ q (fun p : Form (d + 1) D × (Fin d → ℝ) ↦
      chartHessian sign p.1 p.2) := by
  have hderiv : ContDiff ℝ q
      (fderiv ℝ
        (fun p : Form (d + 1) D × (Fin d → ℝ) ↦ chartGradient sign p.1 p.2)) :=
    (contDiff_chartGradient_order (d := d) (D := D) sign (q + 1)).fderiv_right
      (m := q) (by norm_num)
  unfold chartHessian
  exact hderiv.clm_comp contDiff_const

/-- For fixed coefficients, the chart Hessian is smooth to every finite order in chart
coordinates. -/
theorem contDiff_chartHessian_fixed_order {d D : ℕ} (sign : ℝ)
    (G : Form (d + 1) D) (q : ℕ) :
    ContDiff ℝ q (chartHessian sign G) := by
  exact (contDiff_chartHessian_order (d := d) (D := D) sign q).comp
    (contDiff_const.prodMk contDiff_id)

end OptimalConvergenceRates.AverageCase.UpperBounds
