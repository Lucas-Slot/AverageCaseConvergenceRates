import OptimalConvergenceRates.AverageCase.UpperBounds.KostlanChartKernel
import OptimalConvergenceRates.AverageCase.UpperBounds.KostlanChartRotation

/-!
# Fixed-point Kostlan chart jets

Orthogonal coefficient transport identifies the chart gradient with an explicit independent
standard Gaussian coordinate block.  The evaluation coordinate is the independent scalar
shift in the chart Hessian.
-/

open Finset MeasureTheory
open scoped BigOperators InnerProductSpace ProbabilityTheory

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan


theorem hasDerivAt_formEval_line {n D : ℕ} (G : Form n D)
    (x v : Fin n → ℝ) :
    HasDerivAt (fun t : ℝ ↦ G.eval (x + t • v))
      (dot (G.ambientGradient x) v) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    convert (hasDerivAt_const (x := (0 : ℝ)) x).add
      ((hasDerivAt_id' (0 : ℝ)).smul_const v) using 1
    all_goals simp
  have h := (QuarticConvergence.hasFDerivAt_mvPolynomial_eval G.toMvPolynomial x).comp_hasDerivAt_of_eq
    0 hline (by simp)
  convert h using 1
  · rfl
  · simp [QuarticConvergence.mvPolynomialEvalFDeriv, Form.ambientGradient, dot, mul_comm]

theorem orthogonalPoint_add_smul {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (x v : Fin n → ℝ) (t : ℝ) :
    orthogonalPoint Q (x + t • v) =
      orthogonalPoint Q x + t • orthogonalPoint Q v := by
  funext i
  change (Q (WithLp.toLp 2 (x + t • v))) i =
    (Q (WithLp.toLp 2 x)) i + t * (Q (WithLp.toLp 2 v)) i
  rw [show WithLp.toLp 2 (x + t • v) =
    WithLp.toLp 2 x + t • WithLp.toLp 2 v by rfl, map_add, map_smul]
  rfl

/-- Directional derivatives of a Kostlan form are equivariant under simultaneous ambient
and coefficient rotation. -/
theorem dot_ambientGradient_coefficientRotation {n D : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (z : StandardCoeff n D) (x v : Fin n → ℝ) :
    dot ((standardToForm (coefficientRotation (D := D) Q z)).ambientGradient
        (orthogonalPoint Q x)) (orthogonalPoint Q v) =
      dot ((standardToForm z).ambientGradient x) v := by
  let GQ := standardToForm (coefficientRotation (D := D) Q z)
  let G := standardToForm z
  have hleft := hasDerivAt_formEval_line GQ
    (orthogonalPoint Q x) (orthogonalPoint Q v)
  have hright := hasDerivAt_formEval_line G x v
  have hfun : (fun t : ℝ ↦ GQ.eval
      (orthogonalPoint Q x + t • orthogonalPoint Q v)) =
      fun t ↦ G.eval (x + t • v) := by
    funext t
    rw [← orthogonalPoint_add_smul]
    change evalStandard (coefficientRotation (D := D) Q z)
      (orthogonalPoint Q (x + t • v)) = evalStandard z (x + t • v)
    exact evalStandard_coefficientRotation_orthogonalPoint Q z (x + t • v)
  rw [hfun] at hleft
  exact hleft.unique hright

/-- The form obtained by expressing standard coefficients in the orthogonal frame adapted
to the chart point. -/
def chartRotatedForm {d D : ℕ} {sign : ℝ} (hsign : sign ^ 2 = 1)
    (u : Fin d → ℝ) (z : StandardCoeff (d + 1) D) : Form (d + 1) D :=
  standardToForm (coefficientRotation (D := D) (stereographicRotation hsign u) z)


/-- In the chart-adapted coefficient frame, every chart-gradient coordinate is a fixed
multiple of its corresponding independent standard Gaussian coordinate. -/
theorem chartGradient_chartRotatedForm {d D : ℕ} (hD : 0 < D)
    {sign : ℝ} (hsign : sign ^ 2 = 1) (u : Fin d → ℝ)
    (z : StandardCoeff (d + 1) D) (a : Fin d) :
    chartGradient sign (chartRotatedForm hsign u z) u a =
      chartScale u * Real.sqrt D * sign ^ (D - 1) *
        z (poleLinearIndex d D hD a) := by
  let Q := stereographicRotation hsign u
  have htransport := dot_ambientGradient_coefficientRotation Q z
    (polePoint d sign) (Pi.single a.castSucc 1)
  rw [orthogonalPoint_stereographicRotation_polePoint hsign u,
    orthogonalPoint_stereographicRotation_tangentBasis hsign u a] at htransport
  have hpole : dot ((standardToForm z).ambientGradient (polePoint d sign))
      (Pi.single a.castSucc 1) =
      Real.sqrt D * z (poleLinearIndex d D hD a) * sign ^ (D - 1) := by
    rw [show dot ((standardToForm z).ambientGradient (polePoint d sign))
        (Pi.single a.castSucc 1) =
        (standardToForm z).ambientGradient (polePoint d sign) a.castSucc by
      unfold dot
      rw [Finset.sum_eq_single a.castSucc]
      · simp
      · intro i _hi hia
        simp [hia]
      · simp]
    rw [ambientGradient_pole_castSucc hD, standardToForm_poleLinearIndex]
  rw [hpole] at htransport
  change dot ((chartRotatedForm hsign u z).ambientGradient (stereographic sign u))
      ((chartScale u)⁻¹ • stereographicDifferential sign u (Pi.single a 1)) = _
    at htransport
  have hscale : chartScale u ≠ 0 := ne_of_gt (chartScale_pos u)
  rw [show dot ((chartRotatedForm hsign u z).ambientGradient (stereographic sign u))
      ((chartScale u)⁻¹ • stereographicDifferential sign u (Pi.single a 1)) =
      (chartScale u)⁻¹ * dot
        ((chartRotatedForm hsign u z).ambientGradient (stereographic sign u))
        (stereographicDifferential sign u (Pi.single a 1)) by
      unfold dot
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Pi.smul_apply, smul_eq_mul]
      ring] at htransport
  change (chartScale u)⁻¹ * chartGradient sign (chartRotatedForm hsign u z) u a = _
    at htransport
  calc
    chartGradient sign (chartRotatedForm hsign u z) u a =
        chartScale u * ((chartScale u)⁻¹ *
          chartGradient sign (chartRotatedForm hsign u z) u a) := by
            rw [← mul_assoc, mul_inv_cancel₀ hscale, one_mul]
    _ = chartScale u *
        (Real.sqrt D * z (poleLinearIndex d D hD a) * sign ^ (D - 1)) := by
          rw [htransport]
    _ = chartScale u * Real.sqrt D * sign ^ (D - 1) *
        z (poleLinearIndex d D hD a) := by ring


/-- Unit standard-coordinate vector for the pure pole-value monomial. -/
def poleValueBasis (d D : ℕ) : StandardCoeff (d + 1) D :=
  EuclideanSpace.single (poleValueIndex d D) 1

theorem evaluationVector_polePoint {d D : ℕ} (sign : ℝ) :
    evaluationVector (d + 1) D (polePoint d sign) =
      sign ^ D • poleValueBasis d D := by
  apply ext_inner_right ℝ
  intro z
  rw [inner_evaluationVector_right]
  change (standardToForm z).eval (polePoint d sign) = _
  rw [eval_standardToForm_polePoint]
  simp [poleValueBasis, inner_smul_left, EuclideanSpace.inner_single_left,
    RCLike.inner_apply, mul_comm]

theorem pow_eq_one_of_sq_eq_one_of_even {D : ℕ} {sign : ℝ}
    (hsign : sign ^ 2 = 1) (hEven : Even D) : sign ^ D = 1 := by
  obtain ⟨r, rfl⟩ := hEven
  rw [pow_add, ← mul_pow, ← pow_two, hsign, one_pow]

theorem evaluationVector_polePoint_eq_basis_of_even {d D : ℕ} {sign : ℝ}
    (hsign : sign ^ 2 = 1) (hEven : Even D) :
    evaluationVector (d + 1) D (polePoint d sign) = poleValueBasis d D := by
  rw [evaluationVector_polePoint, pow_eq_one_of_sq_eq_one_of_even hsign hEven, one_smul]

/-- The chart rotation sends the pole-value coordinate to the evaluation representer at
the chart point. -/
theorem coefficientRotation_poleValueBasis {d D : ℕ} {sign : ℝ}
    (hsign : sign ^ 2 = 1) (hEven : Even D) (u : Fin d → ℝ) :
    coefficientRotation (D := D) (stereographicRotation hsign u) (poleValueBasis d D) =
      evaluationVector (d + 1) D (stereographic sign u) := by
  rw [← evaluationVector_polePoint_eq_basis_of_even hsign hEven]
  rw [coefficientRotation_evaluationVector]
  rw [orthogonalPoint_stereographicRotation_polePoint hsign u]


/-- Remove the scalar pole-value coordinate while retaining every other independent
standard coordinate. -/
def removePoleValue {d D : ℕ} (z : StandardCoeff (d + 1) D) :
    StandardCoeff (d + 1) D :=
  z - z (poleValueIndex d D) • poleValueBasis d D

@[simp]
theorem removePoleValue_value {d D : ℕ} (z : StandardCoeff (d + 1) D) :
    removePoleValue z (poleValueIndex d D) = 0 := by
  simp [removePoleValue, poleValueBasis]

theorem removePoleValue_add_value {d D : ℕ} (z : StandardCoeff (d + 1) D) :
    removePoleValue z + z (poleValueIndex d D) • poleValueBasis d D = z := by
  rw [removePoleValue, sub_add_cancel]

theorem chartRotatedForm_decomposition {d D : ℕ} {sign : ℝ}
    (hsign : sign ^ 2 = 1) (hEven : Even D) (u : Fin d → ℝ)
    (z : StandardCoeff (d + 1) D) :
    chartRotatedForm hsign u z =
      chartRotatedForm hsign u (removePoleValue z) +
        z (poleValueIndex d D) • chartKernelForm sign u := by
  conv_lhs => rw [← removePoleValue_add_value z]
  unfold chartRotatedForm
  rw [map_add, map_smul, coefficientRotation_poleValueBasis hsign hEven u]
  funext a
  simp [standardToForm, chartKernelForm]
  ring

/-- After freezing all non-value coordinates, the chart Hessian is an exact scalar Gaussian
shift of a fixed endomorphism. -/
theorem chartHessian_chartRotatedForm_decomposition {d D : ℕ} {sign : ℝ}
    (hsign : sign ^ 2 = 1) (hEven : Even D) (u : Fin d → ℝ)
    (z : StandardCoeff (d + 1) D) :
    chartHessian sign (chartRotatedForm hsign u z) u =
      chartHessian sign (chartRotatedForm hsign u (removePoleValue z)) u -
        ((D : ℝ) * chartScale u ^ 2 * z (poleValueIndex d D)) •
          ContinuousLinearMap.id ℝ (Fin d → ℝ) := by
  rw [chartRotatedForm_decomposition hsign hEven, chartHessian_add,
    chartHessian_smul, chartHessian_chartKernelForm hsign]
  rw [smul_smul]
  module

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
