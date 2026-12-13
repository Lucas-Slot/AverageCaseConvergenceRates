import OptimalConvergenceRates.StretchedExponentialConvergence.GlobalPartition
import OptimalConvergenceRates.StretchedExponentialConvergence.ConditionedNormPositivity

/-!
# The constant-height square at a positive local minimum

Multiplying the square root of a center's nonnegative height by the existing local
cutoff adds the missing square without introducing any inverse height dependence.
-/

noncomputable section

open scoped ContDiff Topology

namespace OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant

variable {n : ℕ}

/-- The additional square factor for the height of a local minimum. -/
def localHeightFactor (p : MvPolynomial (Fin n) ℝ) (η α : ℝ)
    (z y : UnitAddTorus (Fin n)) : ℝ :=
  Real.sqrt (centeredCosineLift p z) * torusLocalCutoff η α z y

theorem localHeightFactor_sq (p : MvPolynomial (Fin n) ℝ) (η α : ℝ)
    (z y : UnitAddTorus (Fin n)) :
    localHeightFactor p η α z y ^ 2 =
      torusLocalCutoff η α z y ^ 2 * centeredCosineLift p z := by
  rw [localHeightFactor, mul_pow, Real.sq_sqrt (centeredCosineLift_nonneg p z)]
  ring

theorem continuous_localHeightFactor (p : MvPolynomial (Fin n) ℝ) {η α : ℝ}
    (hη : 0 < η) (hα : 0 < α) (hαhalf : α < 1 / 2)
    (z : UnitAddTorus (Fin n)) : Continuous (localHeightFactor p η α z) :=
  continuous_const.mul (contDiff_partitionLocal.continuous.comp
    (continuous_torusCutoff hη hα hαhalf z))

theorem contDiff_realLocalHeightFactor (p : MvPolynomial (Fin n) ℝ) {η α : ℝ}
    (hη : 0 < η) (hα : 0 < α) (hαhalf : α < 1 / 2)
    (z : UnitAddTorus (Fin n)) :
    ContDiff ℝ ∞ (fun y : Fin n → ℝ ↦
      localHeightFactor p η α z (fun i ↦ (y i : UnitAddCircle))) :=
  contDiff_const.mul (contDiff_realTorusLocalCutoff hη hα hαhalf z)

theorem hasGevreyDerivBoundAt_localHeightFactor_update
    (p : MvPolynomial (Fin n) ℝ) {η α U : ℝ}
    (hη : 0 < η) (hα : 0 < α) (hαhalf : α < 1 / 2)
    (hbudget : centeredCubeFourierNorm p ≤ U)
    (z : UnitAddTorus (Fin n)) (y : Fin n → ℝ) (j : Fin n) (s : ℝ) :
    HasGevreyDerivBoundAt (fun u ↦ localHeightFactor p η α z
      (fun i ↦ (Function.update y j u i : UnitAddCircle))) s η
      (Real.sqrt U * partitionAmplitude (gevreyPeriodicBumpAmplitude η))
      (globalCutoffBase η α) := by
  have hheight : centeredCosineLift p z ≤ U :=
    (le_abs_self _).trans ((abs_centeredCosineLift_le_centeredCubeFourierNorm p z).trans hbudget)
  have h := ((hasGevreyDerivBoundAt_normalizedTorusCutoff_update
    hη hα hαhalf z y j s).1).const_mul (Real.sqrt (centeredCosineLift p z))
  apply h.mono_amplitude _ (globalCutoffBase_pos η hα).le
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hheight)
    (partitionAmplitude_pos (gevreyPeriodicBumpAmplitude_pos η).le).le

end OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant
