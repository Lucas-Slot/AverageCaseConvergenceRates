import OptimalConvergenceRates.StretchedExponentialConvergence.LocalSupportedFactor
import OptimalConvergenceRates.StretchedExponentialConvergence.GlobalPartition
import OptimalConvergenceRates.StretchedExponentialConvergence.GevreyConvergence

/-!
# Explicit uniform parameters

Every definition here precedes the polynomial and its minimizer witnesses. The only
inputs are dimension, degree, the centered Fourier budget, conditioning, and the
requested exponent. Triangular factor constants use specified finite recurrences.
-/

noncomputable section

namespace OptimalConvergenceRates.StretchedExponentialConvergence

/-- The derivative base of a degree-bounded cosine lift. -/
def polynomialDerivativeBase (D : ℕ) : ℝ := 2 * Real.pi * D

theorem polynomialDerivativeBase_nonneg (D : ℕ) : 0 ≤ polynomialDerivativeBase D := by
  unfold polynomialDerivativeBase
  positivity

/-- Packing bounds the number of local rows plus the one exterior factor. -/
def conditionedFactorCount (n : ℕ) (α : ℝ) : ℝ := (n : ℝ) / (2 * α) ^ n + 1

theorem conditionedFactorCount_pos (n : ℕ) {α : ℝ} (hα : 0 < α) :
    0 < conditionedFactorCount n α := by unfold conditionedFactorCount; positivity

/-- A common amplitude for every local and exterior factor. -/
def conditionedFactorAmplitude (n D : ℕ) (U α _β lam η : ℝ) : ℝ :=
  max 1 (max
    (localFactorAmplitude n η (lam / 2) (U * polynomialDerivativeBase D ^ 2))
    (globalCutoffUniformAmplitude n η α * Real.sqrt U))

/-- A common derivative base for every local and exterior factor. -/
def conditionedFactorBase (n D : ℕ) (U α β lam η : ℝ) : ℝ :=
  max 1 (max
    (localFactorBase n η α (lam / 2) (U * polynomialDerivativeBase D ^ 2)
      (polynomialDerivativeBase D))
    (exteriorFactorBase η β U (polynomialDerivativeBase D) (globalCutoffBase η α)))

theorem conditionedFactorAmplitude_pos (n D : ℕ) (U α β lam η : ℝ) :
    0 < conditionedFactorAmplitude n D U α β lam η :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

theorem conditionedFactorBase_pos (n D : ℕ) (U α β lam η : ℝ) :
    0 < conditionedFactorBase n D U α β lam η :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

theorem localFactorAmplitude_le_conditioned (n D : ℕ) (U α β lam η : ℝ) :
    localFactorAmplitude n η (lam / 2) (U * polynomialDerivativeBase D ^ 2) ≤
      conditionedFactorAmplitude n D U α β lam η :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem exteriorFactorAmplitude_le_conditioned (n D : ℕ) (U α β lam η : ℝ) :
    globalCutoffUniformAmplitude n η α * Real.sqrt U ≤
      conditionedFactorAmplitude n D U α β lam η :=
  (le_max_right _ _).trans (le_max_right _ _)

theorem localFactorBase_le_conditioned (n D : ℕ) (U α β lam η : ℝ) :
    localFactorBase n η α (lam / 2) (U * polynomialDerivativeBase D ^ 2)
      (polynomialDerivativeBase D) ≤ conditionedFactorBase n D U α β lam η :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem exteriorFactorBase_le_conditioned (n D : ℕ) (U α β lam η : ℝ) :
    exteriorFactorBase η β U (polynomialDerivativeBase D) (globalCutoffBase η α) ≤
      conditionedFactorBase n D U α β lam η :=
  (le_max_right _ _).trans (le_max_right _ _)


end OptimalConvergenceRates.StretchedExponentialConvergence
