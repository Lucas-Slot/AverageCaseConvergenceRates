/-
  OptimalConvergenceRates/AverageCase/Kostlan/StandardCoordinates.lean

  Euclidean standard-Gaussian coordinates for the Kostlan ensemble.
-/
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import OptimalConvergenceRates.AverageCase.Kostlan.BombieriWeyl

open Finset MeasureTheory
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace Kostlan

/-- Orthonormal Kostlan coefficients. In these coordinates the law is Mathlib's standard
Gaussian measure and the Euclidean norm is the Bombieri--Weyl norm. -/
abbrev StandardCoeff (n D : ℕ) := EuclideanSpace ℝ (MonomialIndex n D)

/-- The concrete standard Gaussian distribution behind the Kostlan coefficient model. -/
abbrev standardLaw (n D : ℕ) : Measure (StandardCoeff n D) :=
  ProbabilityTheory.stdGaussian (StandardCoeff n D)

/-- Convert orthonormal coefficients to ordinary monomial coefficients. -/
def standardToForm {n D : ℕ} (z : StandardCoeff n D) : Form n D :=
  fun a ↦ Real.sqrt (variance a : ℝ) * z a

/-- Convert ordinary monomial coefficients to orthonormal Kostlan coordinates. -/
def formToStandard {n D : ℕ} (G : Form n D) : StandardCoeff n D :=
  WithLp.toLp 2 fun a ↦ G a / Real.sqrt (variance a : ℝ)

theorem sqrt_variance_pos {n D : ℕ} (a : MonomialIndex n D) :
    0 < Real.sqrt (variance a : ℝ) := by
  exact Real.sqrt_pos.2 (NNReal.coe_pos.2 (variance_pos a))

@[simp]
theorem standardToForm_formToStandard {n D : ℕ} (G : Form n D) :
    standardToForm (formToStandard G) = G := by
  funext a
  simp only [standardToForm, formToStandard, PiLp.toLp_apply]
  field_simp [ne_of_gt (sqrt_variance_pos a)]

@[simp]
theorem formToStandard_standardToForm {n D : ℕ} (z : StandardCoeff n D) :
    formToStandard (standardToForm z) = z := by
  ext a
  simp only [formToStandard, standardToForm, PiLp.toLp_apply]
  field_simp [ne_of_gt (sqrt_variance_pos a)]

/-- The Bombieri--Weyl norm is exactly the Euclidean norm of standard coordinates. -/
theorem bwNorm_standardToForm {n D : ℕ} (z : StandardCoeff n D) :
    Form.bwNorm (standardToForm z) = ‖z‖ := by
  have hsum :
      ∑ a, (Real.sqrt (variance a : ℝ) * z a) ^ 2 / (variance a : ℝ) =
        ‖z‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro a _
    have hv : 0 < (variance a : ℝ) := NNReal.coe_pos.2 (variance_pos a)
    rw [mul_pow, Real.sq_sqrt hv.le]
    field_simp [ne_of_gt hv]
  unfold Form.bwNorm standardToForm
  rw [hsum, Real.sqrt_sq (norm_nonneg z)]

theorem continuous_standardToForm {n D : ℕ} :
    Continuous (standardToForm : StandardCoeff n D → Form n D) := by
  unfold standardToForm
  fun_prop

theorem measurable_standardToForm {n D : ℕ} :
    Measurable (standardToForm : StandardCoeff n D → Form n D) :=
  continuous_standardToForm.measurable

theorem continuous_formToStandard {n D : ℕ} :
    Continuous (formToStandard : Form n D → StandardCoeff n D) := by
  unfold formToStandard
  fun_prop

theorem measurable_formToStandard {n D : ℕ} :
    Measurable (formToStandard : Form n D → StandardCoeff n D) :=
  continuous_formToStandard.measurable

/-- The Kostlan law presented directly as the pushforward of Mathlib's standard Gaussian. -/
def lawFromStandard (n D : ℕ) : Measure (Form n D) :=
  (standardLaw n D).map standardToForm

end Kostlan
end AverageCase
end OptimalConvergenceRates

end
