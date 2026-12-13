import OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant.Invariant
import OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant.BudgetScaling
import OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant.AllMinimaFactors

/-!
# Parameter-only budgets with explicit powers of the Hessian bound

The unit-curvature radius and gap determine fixed constants. Their dependence on
`t` is isolated in `t⁻ⁿ` for factor counts/amplitudes and `t⁻³` for derivative bases.
The local amplitude and base supplied by whitening are independent of `t`.
-/

noncomputable section

namespace OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant

theorem hessianRadius_eq_unit_mul (n D : ℕ) (U t : ℝ) :
    hessianRadius n D U t = hessianRadius n D U 1 * t := by
  unfold hessianRadius
  ring

theorem hessianGap_eq_unit_mul (n D : ℕ) (U t : ℝ) :
    hessianGap n D U t = hessianGap n D U 1 * t ^ 3 := by
  unfold hessianGap hessianRadius
  ring

/-- A bound at unit curvature for the total number of square factors. -/
def hessianFactorCount (n D : ℕ) (U : ℝ) : ℝ :=
  allMinimaFactorCount n (hessianRadius n D U 1)

/-- A fixed common amplitude, incorporating local rows, heights, and the exterior. -/
def hessianFactorAmplitude (n D : ℕ) (U η Clocal : ℝ) : ℝ :=
  max 1 (max Clocal
    (max (Real.sqrt U * partitionAmplitude (gevreyPeriodicBumpAmplitude η))
      (globalCutoffUniformAmplitude n η (hessianRadius n D U 1) * Real.sqrt U)))

/-- A fixed common base whose cubic inverse-curvature scaling covers all patches. -/
def hessianFactorBase (n D : ℕ) (U η Blocal : ℝ) : ℝ :=
  max 1 (max Blocal
    (max (globalCutoffBase η (hessianRadius n D U 1))
      (exteriorFactorBase η (hessianGap n D U 1) U (polynomialDerivativeBase D)
        (globalCutoffBase η (hessianRadius n D U 1)))))

theorem hessianFactorCount_pos (n D : ℕ) {U : ℝ} (hU : 0 ≤ U) :
    0 < hessianFactorCount n D U := by
  have hα := hessianRadius_pos n D hU (by norm_num : (0 : ℝ) < 1)
  unfold hessianFactorCount allMinimaFactorCount
  positivity

theorem hessianFactorAmplitude_pos (n D : ℕ) (U η C : ℝ) :
    0 < hessianFactorAmplitude n D U η C :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

theorem hessianFactorBase_pos (n D : ℕ) (U η B : ℝ) :
    0 < hessianFactorBase n D U η B :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

theorem self_le_div_pow {C t : ℝ} (hC : 0 ≤ C) (ht : 0 < t) (ht₁ : t ≤ 1) (n : ℕ) :
    C ≤ C / t ^ n :=
  (le_div_iff₀ (pow_pos ht n)).2 (mul_le_of_le_one_right hC (pow_le_one₀ ht.le ht₁))

theorem div_le_div_cube {C t : ℝ} (hC : 0 ≤ C) (ht : 0 < t) (ht₁ : t ≤ 1) :
    C / t ≤ C / t ^ 3 := by
  apply div_le_div_of_nonneg_left hC (pow_pos ht 3)
  calc
    t ^ 3 = t * t ^ 2 := by ring
    _ ≤ t * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ ht.le ht₁) ht.le
    _ = t := mul_one _

theorem allMinimaFactorCount_scaled_le (n : ℕ) {α t : ℝ}
    (_hα : 0 < α) (ht : 0 < t) (ht₁ : t ≤ 1) :
    allMinimaFactorCount n (α * t) ≤ allMinimaFactorCount n α / t ^ n := by
  have hone := self_le_div_pow (by norm_num : (0 : ℝ) ≤ 1) ht ht₁ n
  unfold allMinimaFactorCount
  have hden : (2 * (α * t)) ^ n = (2 * α) ^ n * t ^ n := by
    rw [← mul_pow]
    congr 1
    ring
  rw [hden, div_mul_eq_div_div, add_div (((n : ℝ) + 1) / (2 * α) ^ n) 1]
  exact add_le_add le_rfl hone

theorem globalCutoffUniformAmplitude_scaled_le (n : ℕ) (η : ℝ) {α t : ℝ}
    (_hα : 0 < α) (ht : 0 < t) (ht₁ : t ≤ 1) :
    globalCutoffUniformAmplitude n η (α * t) ≤
      globalCutoffUniformAmplitude n η α / t ^ n := by
  have hone := self_le_div_pow (by norm_num : (0 : ℝ) ≤ 1) ht ht₁ n
  unfold globalCutoffUniformAmplitude
  have hden : (2 * (α * t)) ^ n = (2 * α) ^ n * t ^ n := by
    rw [← mul_pow]
    congr 1
    ring
  rw [hden, div_mul_eq_div_div,
    add_div 1 ((partitionAmplitude (gevreyPeriodicBumpAmplitude η) + 1) / (2 * α) ^ n)]
  exact add_le_add hone le_rfl

theorem allMinimaFactorCount_le_hessianFactorCount (n D : ℕ) {U t : ℝ}
    (hU : 0 ≤ U) (ht : 0 < t) (ht₁ : t ≤ 1) :
    allMinimaFactorCount n (hessianRadius n D U t) ≤ hessianFactorCount n D U / t ^ n := by
  rw [hessianRadius_eq_unit_mul]
  exact allMinimaFactorCount_scaled_le n (hessianRadius_pos n D hU (by norm_num)) ht ht₁

theorem local_le_hessianFactorAmplitude (n D : ℕ) (U η C : ℝ) :
    C ≤ hessianFactorAmplitude n D U η C :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem height_le_hessianFactorAmplitude (n D : ℕ) (U η C : ℝ) :
    Real.sqrt U * partitionAmplitude (gevreyPeriodicBumpAmplitude η) ≤
      hessianFactorAmplitude n D U η C :=
  (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem exterior_le_hessianFactorAmplitude (n D : ℕ) (U η C : ℝ) :
    globalCutoffUniformAmplitude n η (hessianRadius n D U 1) * Real.sqrt U ≤
      hessianFactorAmplitude n D U η C :=
  (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem local_le_hessianFactorBase (n D : ℕ) (U η B : ℝ) :
    B ≤ hessianFactorBase n D U η B :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem cutoff_le_hessianFactorBase (n D : ℕ) (U η B : ℝ) :
    globalCutoffBase η (hessianRadius n D U 1) ≤ hessianFactorBase n D U η B :=
  (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem exterior_le_hessianFactorBase (n D : ℕ) (U η B : ℝ) :
    exteriorFactorBase η (hessianGap n D U 1) U (polynomialDerivativeBase D)
      (globalCutoffBase η (hessianRadius n D U 1)) ≤ hessianFactorBase n D U η B :=
  (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem height_le_scaled_hessianFactorAmplitude (n D : ℕ) (U η C : ℝ)
    {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) :
    Real.sqrt U * partitionAmplitude (gevreyPeriodicBumpAmplitude η) ≤
      hessianFactorAmplitude n D U η C / t ^ n :=
  (height_le_hessianFactorAmplitude n D U η C).trans
    (self_le_div_pow (hessianFactorAmplitude_pos n D U η C).le ht ht₁ n)

theorem exterior_le_scaled_hessianFactorAmplitude (n D : ℕ) {U t : ℝ} (η C : ℝ)
    (hU : 0 ≤ U) (ht : 0 < t) (ht₁ : t ≤ 1) :
    globalCutoffUniformAmplitude n η (hessianRadius n D U t) * Real.sqrt U ≤
      hessianFactorAmplitude n D U η C / t ^ n := by
  rw [hessianRadius_eq_unit_mul]
  calc
    _ ≤ (globalCutoffUniformAmplitude n η (hessianRadius n D U 1) / t ^ n) *
        Real.sqrt U := mul_le_mul_of_nonneg_right
      (globalCutoffUniformAmplitude_scaled_le n η
        (hessianRadius_pos n D hU (by norm_num)) ht ht₁) (Real.sqrt_nonneg U)
    _ = (globalCutoffUniformAmplitude n η (hessianRadius n D U 1) * Real.sqrt U) /
        t ^ n := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (exterior_le_hessianFactorAmplitude n D U η C)
      (pow_pos ht n).le

theorem cutoff_le_scaled_hessianFactorBase (n D : ℕ) {U t : ℝ} (η B : ℝ)
    (hU : 0 ≤ U) (ht : 0 < t) (ht₁ : t ≤ 1) :
    globalCutoffBase η (hessianRadius n D U t) ≤ hessianFactorBase n D U η B / t ^ 3 := by
  rw [hessianRadius_eq_unit_mul, globalCutoffBase_mul η _ ht]
  exact (div_le_div_cube (globalCutoffBase_pos η
    (hessianRadius_pos n D hU (by norm_num))).le ht ht₁).trans
      (div_le_div_of_nonneg_right (cutoff_le_hessianFactorBase n D U η B) (pow_pos ht 3).le)

theorem exterior_le_scaled_hessianFactorBase (n D : ℕ) {U t : ℝ} (η B : ℝ)
    (hU : 0 ≤ U) (ht : 0 < t) (ht₁ : t ≤ 1) :
    exteriorFactorBase η (hessianGap n D U t) U (polynomialDerivativeBase D)
      (globalCutoffBase η (hessianRadius n D U t)) ≤ hessianFactorBase n D U η B / t ^ 3 := by
  rw [hessianGap_eq_unit_mul, hessianRadius_eq_unit_mul, globalCutoffBase_mul η _ ht]
  exact (exteriorFactorBase_scaled_le η _ U _ _ (polynomialDerivativeBase_nonneg D)
    (globalCutoffBase_pos η (hessianRadius_pos n D hU (by norm_num))).le
    (hessianGap_pos n D hU (by norm_num)) ht ht₁).trans
      (div_le_div_of_nonneg_right (exterior_le_hessianFactorBase n D U η B) (pow_pos ht 3).le)

end OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant
