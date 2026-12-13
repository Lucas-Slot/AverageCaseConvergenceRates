import OptimalConvergenceRates.AverageCase.Kostlan.EvaluationKernel
import OptimalConvergenceRates.AverageCase.UpperBounds.ChartHessianLinear
import OptimalConvergenceRates.AverageCase.UpperBounds.RationalChartCritical

/-!
# The evaluation-kernel direction in a stereographic chart

The unit coefficient direction representing evaluation at the chart point has zero chart
gradient there, and its chart Hessian is the scalar matrix `-D * chartScale u ^ 2`.
-/

open Finset
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan


/-- The Kostlan evaluation representer at the chart point `u`. -/
def chartKernelForm {d D : ℕ} (sign : ℝ) (u : Fin d → ℝ) : Form (d + 1) D :=
  standardToForm (evaluationVector (d + 1) D (stereographic sign u))

theorem chartEvaluation_chartKernelForm {d D : ℕ} (sign : ℝ)
    (u v : Fin d → ℝ) :
    chartEvaluation sign (chartKernelForm (D := D) sign u) v =
      dot (stereographic sign u) (stereographic sign v) ^ D := by
  rw [chartEvaluation, chartKernelForm]
  change evalStandard (evaluationVector (d + 1) D (stereographic sign u))
    (stereographic sign v) = _
  rw [← inner_evaluationVector_right, inner_evaluationVector]
  congr 1
  unfold dot
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The chart gradient of the evaluation representer is the differentiated covariance
kernel. -/
theorem chartGradient_chartKernelForm {d D : ℕ} (sign : ℝ)
    (u v : Fin d → ℝ) (a : Fin d) :
    chartGradient sign (chartKernelForm (D := D) sign u) v a =
      (D : ℝ) * dot (stereographic sign u) (stereographic sign v) ^ (D - 1) *
        dot (stereographic sign u)
          (stereographicDifferential sign v (Pi.single a 1)) := by
  let e : Fin d → ℝ := Pi.single a 1
  have hline : HasDerivAt (fun t : ℝ ↦ v + t • e) e 0 := by
    convert (hasDerivAt_const (x := (0 : ℝ)) v).add
      ((hasDerivAt_id' (0 : ℝ)).smul_const e) using 1
    all_goals simp
  have hstereo : HasDerivAt
      (fun t : ℝ ↦ stereographic sign (v + t • e))
      (stereographicDifferential sign v e) 0 := by
    convert (hasFDerivAt_stereographic sign v).comp_hasDerivAt_of_eq 0 hline (by simp)
      using 1
    rfl
  have hdot : HasDerivAt
      (fun t : ℝ ↦ dot (stereographic sign u)
        (stereographic sign (v + t • e)))
      (dot (stereographic sign u) (stereographicDifferential sign v e)) 0 := by
    convert hasDerivAt_dot
      (hasDerivAt_const (0 : ℝ) (stereographic sign u)) hstereo using 1
    simp [dot]
  have hexplicit := hdot.pow D
  have hchart : HasDerivAt
      (fun t : ℝ ↦ chartEvaluation sign (chartKernelForm (D := D) sign u)
        (v + t • e))
      (chartGradient sign (chartKernelForm (D := D) sign u) v a) 0 := by
    have hcomp := (hasFDerivAt_chartEvaluation sign
      (chartKernelForm (D := D) sign u) v).comp_hasDerivAt_of_eq 0 hline (by simp)
    convert hcomp using 1
    · rfl
    · rw [chartEvaluationDifferential_single]
  rw [show (fun t : ℝ ↦ chartEvaluation sign (chartKernelForm (D := D) sign u)
      (v + t • e)) = fun t ↦ dot (stereographic sign u)
        (stereographic sign (v + t • e)) ^ D by
      funext t
      exact chartEvaluation_chartKernelForm sign u (v + t • e)] at hchart
  have h := hchart.unique hexplicit
  simpa [e, Nat.cast_ofNat, mul_assoc] using h


/-- The second chart differential in directions `w` and `e`. -/
def stereographicSecondDifferential {d : ℕ} (sign : ℝ) (u w e : Fin d → ℝ) :
    Fin (d + 1) → ℝ :=
  fderiv ℝ (fun v : Fin d → ℝ ↦ stereographicDifferential sign v e) u w

/-- The normal component of the second chart differential is fixed by the unit-sphere
identity. -/
theorem dot_stereographic_secondDifferential {d : ℕ} {sign : ℝ}
    (hsign : sign ^ 2 = 1) (u w e : Fin d → ℝ) :
    dot (stereographic sign u) (stereographicSecondDifferential sign u w e) =
      -(chartScale u ^ 2 * dot w e) := by
  let Y : (Fin d → ℝ) → (Fin (d + 1) → ℝ) :=
    fun v ↦ stereographicDifferential sign v e
  let r := fderiv ℝ Y u w
  have hline : HasDerivAt (fun t : ℝ ↦ u + t • w) w 0 := by
    convert (hasDerivAt_const (x := (0 : ℝ)) u).add
      ((hasDerivAt_id' (0 : ℝ)).smul_const w) using 1
    all_goals simp
  have hx : HasDerivAt (fun t : ℝ ↦ stereographic sign (u + t • w))
      (stereographicDifferential sign u w) 0 := by
    convert (hasFDerivAt_stereographic sign u).comp_hasDerivAt_of_eq 0 hline (by simp)
      using 1
    rfl
  have hYcont : ContDiff ℝ ⊤ Y :=
    (contDiff_stereographicDifferential sign).clm_apply contDiff_const
  have hy : HasDerivAt (fun t : ℝ ↦ Y (u + t • w)) r 0 := by
    have hY : HasFDerivAt Y (fderiv ℝ Y u) u :=
      (hYcont.differentiable (by simp) u).hasFDerivAt
    convert hY.comp_hasDerivAt_of_eq 0 hline (by simp) using 1
    rfl
  have htangent := hasDerivAt_dot hx hy
  have hfun : (fun t : ℝ ↦ dot (stereographic sign (u + t • w))
      (Y (u + t • w))) = fun _ ↦ 0 := by
    funext t
    exact dot_stereographic_stereographicDifferential_eq_zero hsign (u + t • w) e
  rw [hfun] at htangent
  have hzero : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 0 := hasDerivAt_const 0 0
  have hderiv := htangent.unique hzero
  have hderiv' : dot (stereographicDifferential sign u w)
      (stereographicDifferential sign u e) + dot (stereographic sign u) r = 0 := by
    simpa [Y] using hderiv
  have hr : dot (stereographic sign u) r =
      -dot (stereographicDifferential sign u w)
        (stereographicDifferential sign u e) := by
    linarith
  change dot (stereographic sign u) r = _
  rw [hr, dot_stereographicDifferential hsign]

@[simp]
theorem chartGradient_chartKernelForm_self {d D : ℕ} {sign : ℝ}
    (hsign : sign ^ 2 = 1) (u : Fin d → ℝ) :
    chartGradient sign (chartKernelForm (D := D) sign u) u = 0 := by
  funext a
  rw [chartGradient_chartKernelForm]
  rw [dot_stereographic_stereographicDifferential_eq_zero hsign]
  simp


/-- The evaluation-kernel coefficient is exactly a negative scalar shift of the chart
Hessian. -/
theorem chartHessian_chartKernelForm_apply_apply {d D : ℕ} {sign : ℝ}
    (hsign : sign ^ 2 = 1) (u w : Fin d → ℝ) (a : Fin d) :
    chartHessian sign (chartKernelForm (D := D) sign u) u w a =
      -(D : ℝ) * chartScale u ^ 2 * w a := by
  let x := stereographic sign u
  let e : Fin d → ℝ := Pi.single a 1
  let Y : (Fin d → ℝ) → (Fin (d + 1) → ℝ) :=
    fun v ↦ stereographicDifferential sign v e
  let p := stereographicDifferential sign u w
  let q := stereographicDifferential sign u e
  let r := fderiv ℝ Y u w
  have hline : HasDerivAt (fun t : ℝ ↦ u + t • w) w 0 := by
    convert (hasDerivAt_const (x := (0 : ℝ)) u).add
      ((hasDerivAt_id' (0 : ℝ)).smul_const w) using 1
    all_goals simp
  have hxline : HasDerivAt (fun t : ℝ ↦ stereographic sign (u + t • w)) p 0 := by
    convert (hasFDerivAt_stereographic sign u).comp_hasDerivAt_of_eq 0 hline (by simp)
      using 1
    rfl
  have hYcont : ContDiff ℝ ⊤ Y :=
    (contDiff_stereographicDifferential sign).clm_apply contDiff_const
  have hYline : HasDerivAt (fun t : ℝ ↦ Y (u + t • w)) r 0 := by
    have hY : HasFDerivAt Y (fderiv ℝ Y u) u :=
      (hYcont.differentiable (by simp) u).hasFDerivAt
    convert hY.comp_hasDerivAt_of_eq 0 hline (by simp) using 1
    rfl
  have hbase : HasDerivAt (fun t : ℝ ↦ dot x (stereographic sign (u + t • w)))
      (dot x p) 0 := by
    convert hasDerivAt_dot (hasDerivAt_const (0 : ℝ) x) hxline using 1
    simp [dot]
  have hsecond : HasDerivAt (fun t : ℝ ↦ dot x (Y (u + t • w)))
      (dot x r) 0 := by
    convert hasDerivAt_dot (hasDerivAt_const (0 : ℝ) x) hYline using 1
    simp [dot]
  have hexplicit := ((hbase.pow (D - 1)).const_mul (D : ℝ)).mul hsecond
  have hactualVec : HasDerivAt
      (fun t : ℝ ↦ chartGradient sign (chartKernelForm (D := D) sign u)
        (u + t • w))
      (chartHessian sign (chartKernelForm (D := D) sign u) u w) 0 := by
    convert ((hasFDerivAt_chartGradient sign (chartKernelForm (D := D) sign u) u).comp_hasDerivAt_of_eq
      0 hline (by simp)) using 1
    rfl
  have hactual : HasDerivAt
      (fun t : ℝ ↦ chartGradient sign (chartKernelForm (D := D) sign u)
        (u + t • w) a)
      (chartHessian sign (chartKernelForm (D := D) sign u) u w a) 0 := by
    convert (hasFDerivAt_apply a
      (chartGradient sign (chartKernelForm (D := D) sign u) u)).comp_hasDerivAt_of_eq
      0 hactualVec (by simp) using 1 <;> rfl
  rw [show (fun t : ℝ ↦ chartGradient sign (chartKernelForm (D := D) sign u)
      (u + t • w) a) = fun t ↦
        (D : ℝ) * dot x (stereographic sign (u + t • w)) ^ (D - 1) *
          dot x (Y (u + t • w)) by
      funext t
      exact chartGradient_chartKernelForm sign u (u + t • w) a] at hactual
  have hderiv := hactual.unique hexplicit
  have hxx : dot x x = 1 := by
    dsimp [x]
    simpa [dot, pow_two] using sum_sq_stereographic hsign u
  have hxp : dot x p = 0 := by
    dsimp [x, p]
    exact dot_stereographic_stereographicDifferential_eq_zero hsign u w
  have hxq : dot x q = 0 := by
    dsimp [x, q]
    exact dot_stereographic_stereographicDifferential_eq_zero hsign u e
  have hxr : dot x r = -(chartScale u ^ 2 * dot w e) := by
    simpa [x, Y, r, stereographicSecondDifferential] using
      dot_stereographic_secondDifferential hsign u w e
  have hwe : dot w e = w a := by
    dsimp [e]
    unfold dot
    rw [Finset.sum_eq_single a]
    · simp
    · intro i _hi hia
      simp [hia]
    · simp
  simp only [zero_smul, add_zero] at hderiv
  have hxx' : dot (stereographic sign u) (stereographic sign u) = 1 := by
    simpa [x] using hxx
  have hxp' : dot (stereographic sign u)
      (stereographicDifferential sign u w) = 0 := by simpa [x, p] using hxp
  have hxq' : dot (stereographic sign u)
      (stereographicDifferential sign u e) = 0 := by simpa [x, q] using hxq
  have hxr' : dot (stereographic sign u) r =
      -(chartScale u ^ 2 * dot w e) := by simpa [x] using hxr
  dsimp [x] at hderiv
  rw [hxx', hxp', hxq', hxr', hwe] at hderiv
  calc
    chartHessian sign (chartKernelForm (D := D) sign u) u w a =
        -((D : ℝ) * (chartScale u ^ 2 * w a)) := by
          simpa [hxx'] using hderiv
    _ = -(D : ℝ) * chartScale u ^ 2 * w a := by ring

/-- Bundled scalar-matrix form of the evaluation-kernel chart Hessian. -/
theorem chartHessian_chartKernelForm {d D : ℕ} {sign : ℝ}
    (hsign : sign ^ 2 = 1) (u : Fin d → ℝ) :
    chartHessian sign (chartKernelForm (D := D) sign u) u =
      (-(D : ℝ) * chartScale u ^ 2) • ContinuousLinearMap.id ℝ (Fin d → ℝ) := by
  ext w a
  rw [chartHessian_chartKernelForm_apply_apply hsign]
  rfl

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
