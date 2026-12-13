import OptimalConvergenceRates.AverageCase.UpperBounds.CriticalHessianTopology
import OptimalConvergenceRates.AverageCase.UpperBounds.RationalChartGeometry
import OptimalConvergenceRates.QuarticConvergence.Sphere.Analysis.Radial

/-!
# Differential geometry of the rational charts

This module defines the actual Fréchet differential of stereographic projection and uses it
to construct the coordinate gradient of a coefficient-dependent homogeneous form.
-/

open Finset
open scoped BigOperators Topology

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan

/-- Evaluation of a homogeneous form in one of the two stereographic charts. -/
def chartEvaluation {d D : ℕ} (sign : ℝ) (G : Form (d + 1) D)
    (u : Fin d → ℝ) : ℝ :=
  G.eval (stereographic sign u)

theorem contDiff_stereographic {d : ℕ} (sign : ℝ) :
    ContDiff ℝ ⊤ (stereographic sign : (Fin d → ℝ) → Fin (d + 1) → ℝ) := by
  rw [contDiff_pi]
  intro i
  unfold stereographic chartDenominator
  have hden : ContDiff ℝ ⊤ (fun x : Fin d → ℝ ↦ 1 + ∑ i, x i ^ 2) := by fun_prop
  have hden_ne : ∀ x : Fin d → ℝ, 1 + ∑ i, x i ^ 2 ≠ 0 := fun x ↦ by positivity
  split_ifs with hi
  · have hnum : ContDiff ℝ ⊤ (fun x : Fin d → ℝ ↦ 2 * x ⟨i.val, hi⟩) := by fun_prop
    exact hnum.div hden hden_ne
  · have hnum : ContDiff ℝ ⊤
        (fun x : Fin d → ℝ ↦ sign * (1 - ∑ j, x j ^ 2)) := by fun_prop
    exact hnum.div hden hden_ne

/-- The genuine Fréchet differential of a stereographic chart. -/
def stereographicDifferential {d : ℕ} (sign : ℝ) (u : Fin d → ℝ) :
    (Fin d → ℝ) →L[ℝ] (Fin (d + 1) → ℝ) :=
  fderiv ℝ (stereographic sign) u

theorem hasFDerivAt_stereographic {d : ℕ} (sign : ℝ) (u : Fin d → ℝ) :
    HasFDerivAt (stereographic sign) (stereographicDifferential sign u) u := by
  exact (contDiff_stereographic sign).differentiable (by simp) |>.differentiableAt.hasFDerivAt

theorem continuous_stereographic {d : ℕ} (sign : ℝ) :
    Continuous (stereographic sign : (Fin d → ℝ) → Fin (d + 1) → ℝ) :=
  (contDiff_stereographic sign).continuous

theorem continuous_stereographicDifferential {d : ℕ} (sign : ℝ) :
    Continuous (stereographicDifferential sign :
      (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin (d + 1) → ℝ)) := by
  exact (contDiff_stereographic sign).continuous_fderiv (by simp)

theorem contDiff_stereographicDifferential {d : ℕ} (sign : ℝ) :
    ContDiff ℝ ⊤ (stereographicDifferential sign :
      (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin (d + 1) → ℝ)) := by
  exact (contDiff_stereographic sign).fderiv_right (m := ⊤) (by simp)

/-- Coordinate chart gradient of a form.  Its `a`th coordinate is the ambient gradient
paired with the image of the `a`th coordinate vector under the actual chart differential. -/
def chartGradient {d D : ℕ} (sign : ℝ) (G : Form (d + 1) D)
    (u : Fin d → ℝ) : Fin d → ℝ :=
  fun a ↦ dot (G.ambientGradient (stereographic sign u))
    (stereographicDifferential sign u (Pi.single a 1))

/-- The Fréchet differential of chart evaluation, obtained by the chain rule. -/
def chartEvaluationDifferential {d D : ℕ} (sign : ℝ) (G : Form (d + 1) D)
    (u : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] ℝ :=
  (QuarticConvergence.mvPolynomialEvalFDeriv G.toMvPolynomial
    (stereographic sign u)).comp (stereographicDifferential sign u)

theorem hasFDerivAt_chartEvaluation {d D : ℕ} (sign : ℝ)
    (G : Form (d + 1) D) (u : Fin d → ℝ) :
    HasFDerivAt (chartEvaluation sign G)
      (chartEvaluationDifferential sign G u) u := by
  exact (QuarticConvergence.hasFDerivAt_mvPolynomial_eval G.toMvPolynomial
    (stereographic sign u)).comp u (hasFDerivAt_stereographic sign u)

/-- The coordinate chart gradient is exactly the derivative of chart evaluation on the
standard coordinate directions. -/
theorem chartEvaluationDifferential_single {d D : ℕ} (sign : ℝ)
    (G : Form (d + 1) D) (u : Fin d → ℝ) (a : Fin d) :
    chartEvaluationDifferential sign G u (Pi.single a 1) =
      chartGradient sign G u a := by
  simp [chartEvaluationDifferential, chartGradient, QuarticConvergence.mvPolynomialEvalFDeriv,
    dot, Form.ambientGradient]

theorem contDiff_chartGradient {d D : ℕ} (sign : ℝ) :
    ContDiff ℝ 2 (fun p : Form (d + 1) D × (Fin d → ℝ) ↦
      chartGradient sign p.1 p.2) := by
  rw [contDiff_pi]
  intro a
  unfold chartGradient dot
  apply ContDiff.sum
  intro i _hi
  have hpoint : ContDiff ℝ 2
      (fun p : Form (d + 1) D × (Fin d → ℝ) ↦ stereographic sign p.2) :=
    ((contDiff_stereographic sign).of_le (by simp)).comp contDiff_snd
  have hgrad_i : ContDiff ℝ 2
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
    have hcoeff : ContDiff ℝ 2
        (fun p : Form (d + 1) D × (Fin d → ℝ) ↦ p.1 b) := by fun_prop
    exact hcoeff.mul
      ((QuarticConvergence.mvPolynomial_eval_contDiff
        (MvPolynomial.pderiv i (Kostlan.monomial b)) 2).comp hpoint)
  have hdifferential : ContDiff ℝ 2
      (fun p : Form (d + 1) D × (Fin d → ℝ) ↦
        stereographicDifferential sign p.2 (Pi.single a 1)) :=
    (((contDiff_stereographicDifferential sign).of_le (by simp)).comp contDiff_snd).clm_apply
      contDiff_const
  exact hgrad_i.mul ((contDiff_apply ℝ (fun _ : Fin (d + 1) ↦ ℝ) i).comp hdifferential)

theorem continuous_chartGradient {d D : ℕ} (sign : ℝ) :
    Continuous (fun p : Form (d + 1) D × (Fin d → ℝ) ↦
      chartGradient sign p.1 p.2) := by
  apply continuous_pi
  intro a
  unfold chartGradient dot
  apply continuous_finsetSum Finset.univ
  intro i _hi
  have hpoint : Continuous (fun p : Form (d + 1) D × (Fin d → ℝ) ↦
      stereographic sign p.2) :=
    (continuous_stereographic sign).comp continuous_snd
  have hgrad_i : Continuous (fun p : Form (d + 1) D × (Fin d → ℝ) ↦
      p.1.ambientGradient (stereographic sign p.2) i) := by
    rw [show (fun p : Form (d + 1) D × (Fin d → ℝ) ↦
        p.1.ambientGradient (stereographic sign p.2) i) =
      (fun p ↦ ∑ b, p.1 b * MvPolynomial.eval (stereographic sign p.2)
        (MvPolynomial.pderiv i (Kostlan.monomial b))) by
          funext p
          simp [Form.ambientGradient, Form.toMvPolynomial]]
    exact continuous_finsetSum Finset.univ fun b _ ↦
      ((continuous_apply b).comp continuous_fst).mul
        ((MvPolynomial.continuous_eval
          (MvPolynomial.pderiv i (Kostlan.monomial b))).comp hpoint)
  have hdifferential : Continuous
      (fun p : Form (d + 1) D × (Fin d → ℝ) ↦
        stereographicDifferential sign p.2 (Pi.single a 1)) := by
    exact ((continuous_stereographicDifferential sign).comp continuous_snd).clm_apply
      continuous_const
  exact hgrad_i.mul ((continuous_apply i).comp hdifferential)

theorem measurable_chartGradient {d D : ℕ} (sign : ℝ) :
    Measurable (Function.uncurry
      (chartGradient sign : Form (d + 1) D → (Fin d → ℝ) → Fin d → ℝ)) :=
  (continuous_chartGradient sign).measurable

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
