import OptimalConvergenceRates.AverageCase.UpperBounds.ScalarShiftDeterminant

/-!
Quadratic determinant-weighted bounds for one-dimensional Gaussian scalar windows.
-/

open Matrix MeasureTheory Set Finset
open scoped BigOperators ENNReal Real

noncomputable section
namespace OptimalConvergenceRates.AverageCase.UpperBounds

lemma scalarWindow_eq_Icc (a : ℝ) {c u : ℝ} (hc : 0 < c) :
    {z | |a - c * z| ≤ u} = Icc ((a - u) / c) ((a + u) / c) := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_Icc]
  rw [abs_le]
  constructor
  · intro h
    constructor
    · rw [div_le_iff₀ hc]
      linarith
    · rw [le_div_iff₀ hc]
      linarith
  · intro h
    constructor
    · have hupper := h.2
      rw [le_div_iff₀ hc] at hupper
      linarith
    · have hlower := h.1
      rw [div_le_iff₀ hc] at hlower
      linarith

lemma standardGaussian_scalarWindow_le (a : ℝ) {c u : ℝ}
    (hc : 0 < c) (hu : 0 ≤ u) :
    (ProbabilityTheory.gaussianReal 0 1) {z | |a - c * z| ≤ u} ≤
      ENNReal.ofReal (2 * u / c) := by
  rw [scalarWindow_eq_Icc a hc]
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _)
    ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (by norm_num) hu) hc.le)]
  change (ProbabilityTheory.gaussianReal 0 1).real
      (Icc ((a - u) / c) ((a + u) / c)) ≤ 2 * u / c
  apply (standardGaussian_Icc_le _ _).trans_eq
  have hdiff : (a + u) / c - (a - u) / c = 2 * u / c := by
    field_simp
    ring
  rw [hdiff, max_eq_left]
  exact div_nonneg (mul_nonneg (by norm_num) hu) hc.le

theorem lintegral_weighted_prod_abs_shift_scalarWindow_le {d q : ℕ}
    (a : Fin d → ℝ) {i : Fin d} {c u L : ℝ}
    (hc : 0 < c) (hu : 0 ≤ u) (hu_one : u ≤ 1) (hL_nonneg : 0 ≤ L)
    (hL : ∀ j, |a j| ≤ L) :
    ∫⁻ z in {z | |a i - c * z| ≤ u},
        ENNReal.ofReal ((1 + |z|) ^ q * ∏ j, |a j - c * z|)
        ∂(ProbabilityTheory.gaussianReal 0 1) ≤
      ENNReal.ofReal
        (((1 + (L + 1) / c) ^ q *
          (u * ∏ _j ∈ (Finset.univ.erase i), (2 * L + 1))) * (2 * u / c)) := by
  let B : ℝ := (1 + (L + 1) / c) ^ q *
    (u * ∏ _j ∈ (Finset.univ.erase i), (2 * L + 1))
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have hlen : 0 ≤ 2 * u / c := div_nonneg (mul_nonneg (by norm_num) hu) hc.le
  calc
    ∫⁻ z in {z | |a i - c * z| ≤ u},
        ENNReal.ofReal ((1 + |z|) ^ q * ∏ j, |a j - c * z|)
        ∂(ProbabilityTheory.gaussianReal 0 1)
        ≤ ∫⁻ _z in {z | |a i - c * z| ≤ u}, ENNReal.ofReal B
            ∂(ProbabilityTheory.gaussianReal 0 1) := by
          apply setLIntegral_mono measurable_const
          intro z hz
          exact ENNReal.ofReal_le_ofReal
            (weighted_prod_abs_shift_le_on_scalarWindow a hc hu hu_one hL_nonneg hL hz)
    _ = ENNReal.ofReal B *
          (ProbabilityTheory.gaussianReal 0 1) {z | |a i - c * z| ≤ u} :=
      setLIntegral_const _ _
    _ ≤ ENNReal.ofReal B * ENNReal.ofReal (2 * u / c) :=
      mul_le_mul_right (standardGaussian_scalarWindow_le (a i) hc hu) _
    _ = ENNReal.ofReal (B * (2 * u / c)) := by
      rw [ENNReal.ofReal_mul hB]
    _ = ENNReal.ofReal
        (((1 + (L + 1) / c) ^ q *
          (u * ∏ _j ∈ (Finset.univ.erase i), (2 * L + 1))) * (2 * u / c)) := rfl

end OptimalConvergenceRates.AverageCase.UpperBounds
