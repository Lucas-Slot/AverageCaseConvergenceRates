import Mathlib.Topology.Order.Compact
import OptimalConvergenceRates.AverageCase.UpperBounds.RationalChartJets

/-!
# Concrete Hessian data for the rational chart detector

The detector Jacobian and minimum stretch are defined from the actual Fréchet derivative of
the chart gradient.  The minimum stretch is the compact minimum of `‖A v‖₂` over Euclidean
unit vectors, so it is continuous without choosing a singular vector.
-/

open Finset Set
open scoped BigOperators Topology

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan

/-- Euclidean unit vectors in chart coordinates. -/
def euclideanUnitSphere (d : ℕ) : Set (Fin d → ℝ) :=
  {v | euclideanNorm v = 1}

theorem euclideanUnitSphere_isClosed (d : ℕ) :
    IsClosed (euclideanUnitSphere d) := by
  exact isClosed_eq continuous_euclideanNorm continuous_const

theorem euclideanUnitSphere_isBounded (d : ℕ) :
    Bornology.IsBounded (euclideanUnitSphere d) := by
  rw [Metric.isBounded_iff_subset_ball (0 : Fin d → ℝ)]
  refine ⟨2, ?_⟩
  intro v hv
  have hvnorm : ‖v‖ ≤ 1 :=
    norm_le_one_of_euclideanNorm_eq_one (show euclideanNorm v = 1 from hv)
  rw [Metric.mem_ball, dist_zero_right]
  linarith

theorem euclideanUnitSphere_isCompact (d : ℕ) :
    IsCompact (euclideanUnitSphere d) :=
  Metric.isCompact_iff_isClosed_bounded.2
    ⟨euclideanUnitSphere_isClosed d, euclideanUnitSphere_isBounded d⟩

/-- Least Euclidean stretch of a continuous endomorphism. -/
def leastStretch {d : ℕ} (A : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) : ℝ :=
  sInf ((fun v ↦ euclideanNorm (A v)) '' euclideanUnitSphere d)

theorem continuous_leastStretch {d : ℕ} :
    Continuous (leastStretch : ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) → ℝ) := by
  apply (euclideanUnitSphere_isCompact d).continuous_sInf
  have happ : Continuous
      (fun p : ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) × (Fin d → ℝ) ↦ p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact continuous_euclideanNorm.comp happ

theorem leastStretch_le_apply {d : ℕ}
    (A : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    {v : Fin d → ℝ} (hv : euclideanNorm v = 1) :
    leastStretch A ≤ euclideanNorm (A v) := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro y ⟨w, _hw, rfl⟩
    exact Real.sqrt_nonneg _
  · exact ⟨v, hv, rfl⟩

/-- The partial derivative of the jointly smooth chart-gradient map in its chart variable. -/
def chartHessian {d D : ℕ} (sign : ℝ) (G : Form (d + 1) D)
    (u : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  (fderiv ℝ
    (fun p : Form (d + 1) D × (Fin d → ℝ) ↦ chartGradient sign p.1 p.2) (G, u)).comp
      (ContinuousLinearMap.inr ℝ (Form (d + 1) D) (Fin d → ℝ))

theorem contDiff_chartHessian {d D : ℕ} (sign : ℝ) :
    ContDiff ℝ 1 (fun p : Form (d + 1) D × (Fin d → ℝ) ↦
      chartHessian sign p.1 p.2) := by
  have hderiv : ContDiff ℝ 1
      (fderiv ℝ
        (fun p : Form (d + 1) D × (Fin d → ℝ) ↦ chartGradient sign p.1 p.2)) :=
    (contDiff_chartGradient (d := d) (D := D) sign).fderiv_right (m := 1) (by norm_num)
  unfold chartHessian
  exact hderiv.clm_comp contDiff_const

theorem continuous_chartHessian {d D : ℕ} (sign : ℝ) :
    Continuous (fun p : Form (d + 1) D × (Fin d → ℝ) ↦
      chartHessian sign p.1 p.2) := by
  have hderiv : Continuous
      (fderiv ℝ
        (fun p : Form (d + 1) D × (Fin d → ℝ) ↦ chartGradient sign p.1 p.2)) :=
    (contDiff_chartGradient (d := d) (D := D) sign).continuous_fderiv (by norm_num)
  unfold chartHessian
  exact hderiv.clm_comp continuous_const

theorem hasFDerivAt_chartGradient {d D : ℕ} (sign : ℝ)
    (G : Form (d + 1) D) (u : Fin d → ℝ) :
    HasFDerivAt (chartGradient sign G) (chartHessian sign G u) u := by
  let F : Form (d + 1) D × (Fin d → ℝ) → (Fin d → ℝ) :=
    fun p ↦ chartGradient sign p.1 p.2
  have hF : DifferentiableAt ℝ F (G, u) :=
    (contDiff_chartGradient (d := d) (D := D) sign).differentiable
      (by norm_num) (G, u)
  have hincl : HasFDerivAt (fun v : Fin d → ℝ ↦ (G, v))
      (ContinuousLinearMap.inr ℝ (Form (d + 1) D) (Fin d → ℝ)) u := by
    fun_prop
  simpa [F, chartHessian] using hF.hasFDerivAt.comp u hincl

/-- The derivative of the chart Hessian in its chart-coordinate variable. -/
def chartThirdDerivative {d D : ℕ} (sign : ℝ) (G : Form (d + 1) D)
    (u : Fin d → ℝ) :
    (Fin d → ℝ) →L[ℝ] ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) :=
  (fderiv ℝ
    (fun p : Form (d + 1) D × (Fin d → ℝ) ↦ chartHessian sign p.1 p.2) (G, u)).comp
      (ContinuousLinearMap.inr ℝ (Form (d + 1) D) (Fin d → ℝ))

theorem continuous_chartThirdDerivative {d D : ℕ} (sign : ℝ) :
    Continuous (fun p : Form (d + 1) D × (Fin d → ℝ) ↦
      chartThirdDerivative sign p.1 p.2) := by
  have hderiv : Continuous
      (fderiv ℝ
        (fun p : Form (d + 1) D × (Fin d → ℝ) ↦ chartHessian sign p.1 p.2)) :=
    (contDiff_chartHessian (d := d) (D := D) sign).continuous_fderiv (by norm_num)
  unfold chartThirdDerivative
  exact hderiv.clm_comp continuous_const

theorem hasFDerivAt_chartHessian {d D : ℕ} (sign : ℝ)
    (G : Form (d + 1) D) (u : Fin d → ℝ) :
    HasFDerivAt (chartHessian sign G) (chartThirdDerivative sign G u) u := by
  have hF : DifferentiableAt ℝ
      (fun p : Form (d + 1) D × (Fin d → ℝ) ↦ chartHessian sign p.1 p.2) (G, u) :=
    (contDiff_chartHessian (d := d) (D := D) sign).differentiable
      (by norm_num) (G, u)
  have hincl : HasFDerivAt (fun v : Fin d → ℝ ↦ (G, v))
      (ContinuousLinearMap.inr ℝ (Form (d + 1) D) (Fin d → ℝ)) u := by
    fun_prop
  change HasFDerivAt
    ((fun p : Form (d + 1) D × (Fin d → ℝ) ↦ chartHessian sign p.1 p.2) ∘
      fun v ↦ (G, v))
    ((fderiv ℝ (fun p : Form (d + 1) D × (Fin d → ℝ) ↦
      chartHessian sign p.1 p.2) (G, u)).comp
        (ContinuousLinearMap.inr ℝ (Form (d + 1) D) (Fin d → ℝ))) u
  exact hF.hasFDerivAt.comp u hincl

/-- Absolute derivative determinant used as the detector Jacobian. -/
def chartJacobian {d D : ℕ} (sign : ℝ) (G : Form (d + 1) D)
    (u : Fin d → ℝ) : ℝ :=
  |LinearMap.det (chartHessian sign G u).toLinearMap|

/-- Least singular stretch used in the detector's small-Hessian event. -/
def chartMinStretch {d D : ℕ} (sign : ℝ) (G : Form (d + 1) D)
    (u : Fin d → ℝ) : ℝ :=
  leastStretch (chartHessian sign G u)

theorem continuous_chartJacobian {d D : ℕ} (sign : ℝ) :
    Continuous (fun p : Form (d + 1) D × (Fin d → ℝ) ↦
      chartJacobian sign p.1 p.2) := by
  exact ((ContinuousLinearMap.continuous_det.comp
    (continuous_chartHessian sign)).abs)

theorem continuous_chartMinStretch {d D : ℕ} (sign : ℝ) :
    Continuous (fun p : Form (d + 1) D × (Fin d → ℝ) ↦
      chartMinStretch sign p.1 p.2) :=
  continuous_leastStretch.comp (continuous_chartHessian sign)

theorem measurable_chartJacobian {d D : ℕ} (sign : ℝ) :
    Measurable (Function.uncurry
      (chartJacobian sign : Form (d + 1) D → (Fin d → ℝ) → ℝ)) :=
  (continuous_chartJacobian sign).measurable

theorem measurable_chartMinStretch {d D : ℕ} (sign : ℝ) :
    Measurable (Function.uncurry
      (chartMinStretch sign : Form (d + 1) D → (Fin d → ℝ) → ℝ)) :=
  (continuous_chartMinStretch sign).measurable

theorem chartMinStretch_le_apply {d D : ℕ} (sign : ℝ)
    (G : Form (d + 1) D) (u v : Fin d → ℝ) (hv : euclideanNorm v = 1) :
    chartMinStretch sign G u ≤ euclideanNorm (chartHessian sign G u v) :=
  leastStretch_le_apply (chartHessian sign G u) hv


/-- Fréchet differential of the ambient polynomial gradient. -/
def ambientGradientDifferential {n D : ℕ} (G : Form n D) (x : Fin n → ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    QuarticConvergence.mvPolynomialEvalFDeriv (MvPolynomial.pderiv i G.toMvPolynomial) x

theorem hasFDerivAt_ambientGradient {n D : ℕ} (G : Form n D) (x : Fin n → ℝ) :
    HasFDerivAt G.ambientGradient (ambientGradientDifferential G x) x := by
  unfold Form.ambientGradient ambientGradientDifferential
  rw [hasFDerivAt_pi]
  intro i
  exact QuarticConvergence.hasFDerivAt_mvPolynomial_eval
    (MvPolynomial.pderiv i G.toMvPolynomial) x

@[simp]
theorem ambientGradientDifferential_apply {n D : ℕ} (G : Form n D)
    (x v : Fin n → ℝ) (i : Fin n) :
    ambientGradientDifferential G x v i =
      ∑ j, G.ambientHessian x i j * v j := by
  simp [ambientGradientDifferential, QuarticConvergence.mvPolynomialEvalFDeriv,
    Form.ambientHessian]

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
