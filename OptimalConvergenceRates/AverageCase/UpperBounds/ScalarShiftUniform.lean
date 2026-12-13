import OptimalConvergenceRates.AverageCase.UpperBounds.ScalarShiftWeightedQuadratic

/-!
# Uniform polynomial form of the scalar-shift estimate

The frozen-matrix estimate is repackaged with one explicit coefficient depending polynomially
on a common eigenvalue bound.  This form can be integrated over the remaining Gaussian
coordinates.
-/

open Finset Matrix MeasureTheory Set
open scoped BigOperators ENNReal Real

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

/-- Explicit coefficient in the determinant-weighted scalar-shift estimate. -/
def scalarShiftCoefficient (d q : ℕ) (c L : ℝ) : ℝ :=
  (d : ℝ) * (8 / c) * (1 + (L + 1) / c) ^ q * (2 * L + 1) ^ d

theorem lintegral_weighted_abs_det_smallStretch_le_coefficient {d q : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian)
    {c u L : ℝ} (hc : 0 < c) (hu : 0 < u) (hu_half : u ≤ 1 / 2)
    (hL_nonneg : 0 ≤ L) (hL : ∀ j, |hM.eigenvalues j| ≤ L) :
    ∫⁻ z in
        {z | HasSmallStretch (M - (c * z) • (1 : Matrix (Fin d) (Fin d) ℝ)) u},
        ENNReal.ofReal
          ((1 + |z|) ^ q * |(M - (c * z) • (1 : Matrix (Fin d) (Fin d) ℝ)).det|)
        ∂(ProbabilityTheory.gaussianReal 0 1) ≤
      ENNReal.ofReal (scalarShiftCoefficient d q c L * u ^ 2) := by
  have hraw := lintegral_weighted_abs_det_smallStretch_le (q := q) hM hc hu hu_half
    hL_nonneg hL
  calc
    ∫⁻ z in
        {z | HasSmallStretch (M - (c * z) • (1 : Matrix (Fin d) (Fin d) ℝ)) u},
        ENNReal.ofReal
          ((1 + |z|) ^ q * |(M - (c * z) • (1 : Matrix (Fin d) (Fin d) ℝ)).det|)
        ∂(ProbabilityTheory.gaussianReal 0 1) ≤
      ∑ i : Fin d, ENNReal.ofReal
        (((1 + (L + 1) / c) ^ q *
          ((2 * u) * ∏ _j ∈ (Finset.univ.erase i), (2 * L + 1))) *
            (2 * (2 * u) / c)) := hraw
    _ ≤ ∑ _i : Fin d, ENNReal.ofReal
        (((1 + (L + 1) / c) ^ q *
          ((2 * u) * (2 * L + 1) ^ d)) * (2 * (2 * u) / c)) := by
      apply Finset.sum_le_sum
      intro i _
      apply ENNReal.ofReal_le_ofReal
      have hbase : 1 ≤ 2 * L + 1 := by linarith
      have hpow :
          ∏ _j ∈ (Finset.univ.erase i), (2 * L + 1) ≤ (2 * L + 1) ^ d := by
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin]
        exact pow_le_pow_right₀ hbase (Nat.sub_le d 1)
      have hA : 0 ≤ (1 + (L + 1) / c) ^ q := by positivity
      have hu0 : 0 ≤ u := hu.le
      have hc0 : 0 ≤ c := hc.le
      gcongr
    _ = ENNReal.ofReal (scalarShiftCoefficient d q c L * u ^ 2) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg d)]
      congr 1
      unfold scalarShiftCoefficient
      ring

theorem scalarShiftCoefficient_nonneg {d q : ℕ} {c L : ℝ}
    (hc : 0 < c) (hL : 0 ≤ L) : 0 ≤ scalarShiftCoefficient d q c L := by
  unfold scalarShiftCoefficient
  positivity

/-- On the chart ball the scalar-shift coefficient is bounded by one fixed polynomial
in the frozen spectral radius.  The deliberately coarse numerical constants keep the
subsequent Gaussian moment argument transparent. -/
theorem scalarShiftCoefficient_le_polynomial {d q : ℕ} {c L : ℝ}
    (hc : 8 / 25 ≤ c) (hL : 0 ≤ L) :
    scalarShiftCoefficient d q c L ≤
      (d : ℝ) * 25 * 5 ^ q * 2 ^ d * (1 + L) ^ (q + d) := by
  have hcpos : 0 < c := by norm_num at hc ⊢; linarith
  have hquarter : (1 / 4 : ℝ) ≤ c := by
    norm_num at hc ⊢
    linarith
  have hcinv : c⁻¹ ≤ (4 : ℝ) := by
    have h := one_div_le_one_div_of_le
      (by norm_num : (0 : ℝ) < 1 / 4) hquarter
    norm_num at h ⊢
    simpa [one_div] using h
  have hshift : 1 + (L + 1) / c ≤ 5 * (1 + L) := by
    rw [div_eq_mul_inv]
    have hmul : (L + 1) * c⁻¹ ≤ (L + 1) * 4 := by
      exact mul_le_mul_of_nonneg_left hcinv (by linarith)
    linarith
  have hdet : 2 * L + 1 ≤ 2 * (1 + L) := by linarith
  have hshift0 : 0 ≤ 1 + (L + 1) / c := by positivity
  have hdet0 : 0 ≤ 2 * L + 1 := by linarith
  have hpow_shift := pow_le_pow_left₀ hshift0 hshift q
  have hpow_det := pow_le_pow_left₀ hdet0 hdet d
  have hcfrac : 8 / c ≤ (25 : ℝ) := by
    rw [div_le_iff₀ hcpos]
    nlinarith
  unfold scalarShiftCoefficient
  calc
    (d : ℝ) * (8 / c) * (1 + (L + 1) / c) ^ q * (2 * L + 1) ^ d
        ≤ (d : ℝ) * 25 * (5 * (1 + L)) ^ q * (2 * (1 + L)) ^ d := by
          gcongr
    _ = (d : ℝ) * 25 * 5 ^ q * 2 ^ d * (1 + L) ^ (q + d) := by
      rw [mul_pow, mul_pow, pow_add]
      ring

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
