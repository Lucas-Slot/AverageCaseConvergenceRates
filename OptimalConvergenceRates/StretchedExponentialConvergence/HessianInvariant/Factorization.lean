import
  OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant.AllMinimaConditioning
import OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant.WhitenedLocalFactors
import OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant.UniformParameters

/-!
# Exact Gevrey square factors from the all-local-minimum Hessian bound

The fixed budgets below depend only on dimension, degree, the centered Fourier
budget, and the Gevrey excess. Curvature appears solely through the proved factors
`t⁻ⁿ` and `t⁻³` in the count/amplitude and derivative-base bounds.
-/

noncomputable section

namespace OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant

/-- The normalized local row amplitude, independent of curvature. -/
def hessianLocalAmplitude (n D : ℕ) (U η : ℝ) : ℝ :=
  whitenedFactorAmplitude n η (3 / 4)
    (whitenedEntryAmplitude n (U * (2 * Real.pi * D) ^ 2))
    (max 1 (U * (2 * Real.pi * D) ^ 2))

/-- The unit-curvature derivative base of a normalized local row. -/
def hessianLocalBase (n D : ℕ) (U η : ℝ) : ℝ :=
  localFactorBase n η (hessianRadius n D U 1) (3 / 4)
    (whitenedEntryAmplitude n (U * (2 * Real.pi * D) ^ 2)) (2 * Real.pi * D)

/-- A fixed amplitude that covers all local rows, center heights, and the exterior. -/
def hessianInvariantFactorAmplitude (n D : ℕ) (U η : ℝ) : ℝ :=
  hessianFactorAmplitude n D U η (hessianLocalAmplitude n D U η)

/-- A fixed base that covers the cubic gap and the normalized local factors. -/
def hessianInvariantFactorBase (n D : ℕ) (U η : ℝ) : ℝ :=
  hessianFactorBase n D U η (hessianLocalBase n D U η)

theorem hessianLocalAmplitude_nonneg (n D : ℕ) (U η : ℝ) :
    0 ≤ hessianLocalAmplitude n D U η :=
  whitenedFactorAmplitude_nonneg n η (3 / 4) _
    (le_trans (by norm_num) (le_max_left _ _))

theorem hessianLocalBase_pos (n D : ℕ) (U η : ℝ) :
    0 < hessianLocalBase n D U η := localFactorBase_pos ..

theorem hessianInvariantFactorAmplitude_pos (n D : ℕ) (U η : ℝ) :
    0 < hessianInvariantFactorAmplitude n D U η := hessianFactorAmplitude_pos ..

theorem hessianInvariantFactorBase_pos (n D : ℕ) (U η : ℝ) :
    0 < hessianInvariantFactorBase n D U η := hessianFactorBase_pos ..

/-- Every local row has the same fixed amplitude and a single inverse-curvature base. -/
theorem hessianLocalFactor_bound {n D : ℕ} (p : MvPolynomial (Fin n) ℝ)
    {U t η : ℝ} (hD : p.totalDegree ≤ D) (hU : 0 ≤ U)
    (ht : 0 < t) (ht₁ : t ≤ 1) (hη : 0 < η)
    (hbudget : centeredCubeFourierNorm p ≤ U) (hcond : CubeLiftLocalMinHessian p t)
    {z : UnitAddTorus (Fin n)} (hz : IsLocalMin (cosineLift p) z)
    (r : Fin n) (y : Fin n → ℝ) (j : Fin n) (s : ℝ) :
    HasGevreyDerivBoundAt (fun u ↦ hessianLocalFactor p D U t η z r
      (fun i ↦ (Function.update y j u i : UnitAddCircle))) s η
      (hessianInvariantFactorAmplitude n D U η / t ^ n)
      (hessianInvariantFactorBase n D U η / t ^ 3) := by
  have h := hasGevreyDerivBoundAt_hessianLocalFactor_update
    p hD hU ht ht₁ hη hbudget hcond hz r y j s
  have hbase : localFactorBase n η (hessianRadius n D U t) (3 / 4)
      (whitenedEntryAmplitude n (U * (2 * Real.pi * D) ^ 2)) ((2 * Real.pi * D) / t) ≤
      hessianInvariantFactorBase n D U η / t ^ 3 := by
    rw [hessianRadius_eq_unit_mul]
    exact ((localFactorBase_scaled_le n η _ (3 / 4) _ _ ht ht₁).trans
      (div_le_div_cube (hessianLocalBase_pos n D U η).le ht ht₁)).trans
        (div_le_div_of_nonneg_right (local_le_hessianFactorBase n D U η _) (pow_pos ht 3).le)
  have hamp : hessianLocalAmplitude n D U η ≤
      hessianInvariantFactorAmplitude n D U η / t ^ n :=
    (local_le_hessianFactorAmplitude n D U η _).trans
      (self_le_div_pow (hessianInvariantFactorAmplitude_pos n D U η).le ht ht₁ n)
  exact (h.mono_base (hessianLocalAmplitude_nonneg n D U η)
    (localFactorBase_pos ..).le hbase).mono_amplitude hamp
      (div_pos (hessianInvariantFactorBase_pos n D U η) (pow_pos ht 3)).le

/-- The sole geometric hypothesis produces actual factors with uniform powers of `t`. -/
theorem CubeLiftLocalMinHessian.exists_gevrey_factors
    {n : ℕ} {p : MvPolynomial (Fin n) ℝ} {t : ℝ}
    (hcond : CubeLiftLocalMinHessian p t) {D : ℕ} {U η : ℝ}
    (hD : p.totalDegree ≤ D) (hU : 0 < U) (ht : 0 < t) (ht₁ : t ≤ 1)
    (hη : 0 < η) (hbudget : centeredCubeFourierNorm p ≤ U) :
    ∃ N : ℕ, ∃ g : Fin N → C(UnitAddTorus (Fin n), ℂ),
      (N : ℝ) ≤ hessianFactorCount n D U / t ^ n ∧
      (∀ a, HasTorusGevreyBound (g a) η
        (hessianInvariantFactorAmplitude n D U η / t ^ n)
        (hessianInvariantFactorBase n D U η / t ^ 3)) ∧
      ∀ y, cosineLift p y - polyMin p = ∑ a, ‖g a y‖ ^ 2 := by
  classical
  obtain ⟨Z, hZ⟩ := hcond.exists_conditionedLocalMinima ht hU.le hD hbudget
  have hα := hessianRadius_pos n D hU.le ht
  have hαhalf := hessianRadius_lt_half n D hU.le ht.le ht₁
  have hβ := hessianGap_pos n D hU.le ht
  let rows (z : Z) := hessianLocalFactor p D U t η z
  have hpoly (y : Fin n → ℝ) (j : Fin n) (s : ℝ) :
      HasGevreyDerivBoundAt (fun u ↦ centeredCosineLift p
        (fun i ↦ (Function.update y j u i : UnitAddCircle))) s η U
        (polynomialDerivativeBase D) := by
    simpa only [centeredCosineLift, cosineLift_coe, polynomialDerivativeBase] using
      (centeredPeriodicCosineLift_update_hasGevreyDerivBoundAt p hD hη.le y j s
        ).mono_amplitude hbudget (polynomialDerivativeBase_nonneg D)
  have hrows (z : Z) (y : UnitAddTorus (Fin n)) :
      ∑ r, rows z r y ^ 2 = torusLocalCutoff η (hessianRadius n D U t) z y ^ 2 *
        (centeredCosineLift p y - centeredCosineLift p z) := by
    simpa only [rows, centeredCosineLift, sub_sub_sub_cancel_right] using
      sum_sq_hessianLocalFactor p hD hU.le ht ht₁ hbudget hcond η
        ((hZ.localMinimum_iff z).2 z.property) y
  obtain ⟨N, g, hN, hG, hfactor⟩ := exists_gevrey_factors_of_local_increments p Z
    hη hα hαhalf hβ hU.le (polynomialDerivativeBase_nonneg D)
    (div_pos (hessianInvariantFactorAmplitude_pos n D U η) (pow_pos ht n)).le
    (div_pos (hessianInvariantFactorBase_pos n D U η) (pow_pos ht 3)).le
    hZ.disjoint hZ.gap hbudget hpoly
    (height_le_scaled_hessianFactorAmplitude n D U η _ ht ht₁)
    (cutoff_le_scaled_hessianFactorBase n D η _ hU.le ht ht₁)
    (exterior_le_scaled_hessianFactorAmplitude n D η _ hU.le ht ht₁)
    (exterior_le_scaled_hessianFactorBase n D η _ hU.le ht ht₁) rows
    (fun z r ↦ continuous_hessianLocalFactor p D hU.le ht ht₁ η z r)
    (fun z r ↦ contDiff_realHessianLocalFactor p D hU.le ht ht₁ η z r)
    (fun z r y j s ↦ hessianLocalFactor_bound p hD hU.le ht ht₁ hη hbudget hcond
      ((hZ.localMinimum_iff z).2 z.property) r y j s) hrows
  exact ⟨N, g, hN.trans (allMinimaFactorCount_le_hessianFactorCount n D hU.le ht ht₁),
    hG, hfactor⟩

end OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant
