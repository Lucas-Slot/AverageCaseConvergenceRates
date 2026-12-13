import OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant.WhitenedFactors
import OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant.WhitenedBounds

/-!
# Actual local factors at every local minimum of the cosine lift

The square identity here is for the increment above the local minimum value.
The global assembly adds that nonnegative height as one further square.
-/

noncomputable section

open Matrix Finset
open scoped ContDiff Topology

namespace OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant

open AverageCase.UpperBounds

variable {n : ℕ}

/-- Fixed-center normalized factors on the original unit torus. -/
def hessianLocalFactor (p : MvPolynomial (Fin n) ℝ) (D : ℕ) (U t η : ℝ)
    (z : UnitAddTorus (Fin n)) (r : Fin n) : UnitAddTorus (Fin n) → ℝ :=
  periodicWhitenedFactor η (hessianRadius n D U t) (1 / 8)
    (whitenedTaylorMatrix p (torusRepresentative z))
    (whiteningCoordinateMatrix (hessianMatrix (periodicCosineLift p) (torusRepresentative z)))
    r z

theorem continuous_hessianLocalFactor (p : MvPolynomial (Fin n) ℝ) (D : ℕ)
    {U t : ℝ} (hU : 0 ≤ U) (ht : 0 < t) (htone : t ≤ 1) (η : ℝ)
    (z : UnitAddTorus (Fin n)) (r : Fin n) :
    Continuous (hessianLocalFactor p D U t η z r) :=
  continuous_periodicWhitenedFactor (hessianRadius_pos n D hU ht)
    (hessianRadius_lt_half n D hU ht.le htone) (by norm_num) _ _
    (contDiff_whitenedTaylorMatrix_entry p _) r z

theorem contDiff_realHessianLocalFactor (p : MvPolynomial (Fin n) ℝ) (D : ℕ)
    {U t : ℝ} (hU : 0 ≤ U) (ht : 0 < t) (htone : t ≤ 1) (η : ℝ)
    (z : UnitAddTorus (Fin n)) (r : Fin n) :
    ContDiff ℝ ∞ (fun y : Fin n → ℝ ↦
      hessianLocalFactor p D U t η z r (fun i ↦ (y i : UnitAddCircle))) :=
  contDiff_realPeriodicWhitenedFactor (hessianRadius_pos n D hU ht)
    (hessianRadius_lt_half n D hU ht.le htone) (by norm_num) _ _
    (contDiff_whitenedTaylorMatrix_entry p _) r z

/-- Normalized local rows have an amplitude independent of the curvature parameter. -/
theorem hasGevreyDerivBoundAt_hessianLocalFactor_update
    (p : MvPolynomial (Fin n) ℝ) {D : ℕ} (hD : p.totalDegree ≤ D)
    {U t η : ℝ} (hU : 0 ≤ U) (ht : 0 < t) (htone : t ≤ 1) (hη : 0 < η)
    (hbudget : centeredCubeFourierNorm p ≤ U) (hcond : CubeLiftLocalMinHessian p t)
    {z : UnitAddTorus (Fin n)} (hz : IsLocalMin (cosineLift p) z)
    (r : Fin n) (y : Fin n → ℝ) (j : Fin n) (s : ℝ) :
    HasGevreyDerivBoundAt (fun u ↦ hessianLocalFactor p D U t η z r
      (fun i ↦ (Function.update y j u i : UnitAddCircle))) s η
      (whitenedFactorAmplitude n η (3 / 4)
        (whitenedEntryAmplitude n (U * (2 * Real.pi * D) ^ 2))
        (max 1 (U * (2 * Real.pi * D) ^ 2)))
      (localFactorBase n η (hessianRadius n D U t) (3 / 4)
        (whitenedEntryAmplitude n (U * (2 * Real.pi * D) ^ 2))
        ((2 * Real.pi * D) / t)) := by
  let w := torusRepresentative z
  have hw : PeriodicHessianLowerBound p t w := hcond z hz w (torusRepresentative_coe z)
  have hH := hessianMatrix_posDef_of_lower ht hw
  have hα := hessianRadius_pos n D hU ht
  have hquad (v : Fin n → ℝ) (hv : ∀ i, |v i| < hessianRadius n D U t) :
      Matrix.HasQuadraticBounds (3 / 4 : ℝ) (5 / 4 : ℝ) (whitenedTaylorMatrix p w v) := by
    apply whitenedTaylorMatrix_hasQuadraticBounds p hD hU ht hbudget w v hw
    exact (pi_norm_le_iff_of_nonneg hα.le).mpr (fun i ↦ by simpa using (hv i).le)
  refine hasGevreyDerivBoundAt_periodicWhitenedFactor_update hη hα
    (hessianRadius_lt_half n D hU ht.le htone)
    (by norm_num) (by norm_num) (by norm_num)
    (whitenedEntryAmplitude_pos n _).le (by positivity) (by positivity) _ _ ?_ hquad ?_ r z y j s
  · intro i k
    apply abs_whiteningCoordinateMatrix_le hH (by positivity)
    intro a
    exact (le_abs_self _).trans (abs_hessianMatrix_periodicCosineLift_le p hD hU hbudget w a a)
  · intro v l a hv i k
    exact hasGevreyDerivBoundAt_whitenedTaylorMatrix_update p hD hU hη.le ht htone
      hbudget w v l a hH (periodicHessianLowerBound_dot hw) (hquad _ hv) i k

theorem periodicCosineLift_sub_eq_sum_whitenedRows
    (p : MvPolynomial (Fin n) ℝ) {D : ℕ} (hD : p.totalDegree ≤ D)
    {U t : ℝ} (hU : 0 ≤ U) (ht : 0 < t) (hbudget : centeredCubeFourierNorm p ≤ U)
    (z v : Fin n → ℝ) (hz : PeriodicHessianLowerBound p t z)
    (hstationary : fderiv ℝ (periodicCosineLift p) z = 0)
    (hv : ‖v‖ ≤ hessianRadius n D U t) :
    periodicCosineLift p (z + v) - periodicCosineLift p z =
      ∑ r : Fin n, (dotProduct
        (scalarTriangularRows n (1 / 8) (whitenedTaylorMatrix p z) r v)
        ((whiteningCoordinateMatrix (hessianMatrix (periodicCosineLift p) z)).mulVec v)) ^ 2 := by
  rw [sub_eq_integratedHessianQuadratic (contDiff_periodicCosineLift p 2) z v hstationary,
    ← dotProduct_integratedHessianMatrix_self (contDiff_periodicCosineLift p 2) z v]
  have hwhite := spectrallyWhitenedMatrix_exact (hessianMatrix_posDef_of_lower ht hz)
    (integratedHessianMatrix (periodicCosineLift p) z v) v
  rw [← hwhite]
  simpa only [whiteningCoordinateMatrix_mulVec, whitenedTaylorMatrix] using
    scalarTriangularRows_exact n (by norm_num : (0 : ℝ) < 1 / 8)
      (by norm_num : 2 * (1 / 8 : ℝ) ≤ 3 / 4) (whitenedTaylorMatrix p z) v
      (whitenedTaylorMatrix_hasQuadraticBounds p hD hU ht hbudget z v hz hv)
      (spectralWhitenedCoordinates (hessianMatrix (periodicCosineLift p) z) v)

/-- The periodic rows represent the increment above the possibly positive local minimum. -/
theorem sum_sq_hessianLocalFactor
    (p : MvPolynomial (Fin n) ℝ) {D : ℕ} (hD : p.totalDegree ≤ D)
    {U t : ℝ} (hU : 0 ≤ U) (ht : 0 < t) (htone : t ≤ 1)
    (hbudget : centeredCubeFourierNorm p ≤ U) (hcond : CubeLiftLocalMinHessian p t)
    (η : ℝ) {z : UnitAddTorus (Fin n)} (hz : IsLocalMin (cosineLift p) z)
    (y : UnitAddTorus (Fin n)) :
    ∑ r, hessianLocalFactor p D U t η z r y ^ 2 =
      torusLocalCutoff η (hessianRadius n D U t) z y ^ 2 *
        (cosineLift p y - cosineLift p z) := by
  have hα := hessianRadius_pos n D hU ht
  apply sum_sq_periodicWhitenedFactor hα (hessianRadius_lt_half n D hU ht.le htone)
    (whitenedTaylorMatrix p (torusRepresentative z))
    (whiteningCoordinateMatrix (hessianMatrix (periodicCosineLift p) (torusRepresentative z)))
    (fun y ↦ cosineLift p y - cosineLift p z) z
  intro v hv
  have hnorm : ‖v‖ ≤ hessianRadius n D U t :=
    (pi_norm_le_iff_of_nonneg hα.le).mpr (fun i ↦ by simpa using (hv i).le)
  have h := periodicCosineLift_sub_eq_sum_whitenedRows p hD hU ht hbudget
    (torusRepresentative z) v (hcond z hz _ (torusRepresentative_coe z))
    (periodicCosineLift_fderiv_eq_zero_of_localMin p hz _ (torusRepresentative_coe z)) hnorm
  have hpoint : (fun i ↦ ((torusRepresentative z + v) i : UnitAddCircle)) =
      z + (fun i ↦ (v i : UnitAddCircle)) := by
    ext i
    simp only [Pi.add_apply, AddCircle.coe_add]
    rw [congrFun (torusRepresentative_coe z) i]
  rw [← cosineLift_coe, ← cosineLift_coe, hpoint, torusRepresentative_coe] at h
  exact h.symm

end OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant
