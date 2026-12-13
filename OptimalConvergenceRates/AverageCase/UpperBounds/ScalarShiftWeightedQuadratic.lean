import OptimalConvergenceRates.AverageCase.UpperBounds.ScalarShiftWeighted

/-!
# Quadratic determinant-weighted scalar-shift bound

The explicit finite spectral-window sum is repackaged as a single positive constant times
`u²`.  This is the exact small-radius power consumed by the detector expectation argument.
-/

open Finset Matrix MeasureTheory Set
open scoped BigOperators ENNReal Real

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

/-- After freezing the Hermitian block and a uniform eigenvalue bound, the
determinant-weighted small-stretch integral is quadratically small in the window radius. -/
theorem exists_lintegral_weighted_abs_det_smallStretch_le_sq {d q : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian)
    {c L : ℝ} (hc : 0 < c) (hL_nonneg : 0 ≤ L)
    (hL : ∀ j, |hM.eigenvalues j| ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 0 < u → u ≤ 1 / 2 →
      ∫⁻ z in
          {z | HasSmallStretch (M - (c * z) • (1 : Matrix (Fin d) (Fin d) ℝ)) u},
          ENNReal.ofReal
            ((1 + |z|) ^ q *
              |(M - (c * z) • (1 : Matrix (Fin d) (Fin d) ℝ)).det|)
          ∂(ProbabilityTheory.gaussianReal 0 1) ≤
        ENNReal.ofReal (C * u ^ 2) := by
  let K : Fin d → ℝ := fun i ↦
    ((1 + (L + 1) / c) ^ q *
      (2 * ∏ _j ∈ (Finset.univ.erase i), (2 * L + 1))) * (4 / c)
  let C : ℝ := ∑ i, K i + 1
  have hbase : 0 < 1 + (L + 1) / c := by positivity
  have hfactor : 0 < 2 * L + 1 := by linarith
  have hK : ∀ i, 0 ≤ K i := by
    intro i
    dsimp [K]
    positivity
  have hC : 0 < C := by
    dsimp [C]
    have hsum : 0 ≤ ∑ i, K i := Finset.sum_nonneg fun i _ ↦ hK i
    linarith
  refine ⟨C, hC, ?_⟩
  intro u hu hu_half
  have hraw := lintegral_weighted_abs_det_smallStretch_le (q := q) hM hc hu hu_half
    hL_nonneg hL
  calc
    ∫⁻ z in
          {z | HasSmallStretch (M - (c * z) • (1 : Matrix (Fin d) (Fin d) ℝ)) u},
          ENNReal.ofReal
            ((1 + |z|) ^ q *
              |(M - (c * z) • (1 : Matrix (Fin d) (Fin d) ℝ)).det|)
          ∂(ProbabilityTheory.gaussianReal 0 1) ≤
        ∑ i : Fin d, ENNReal.ofReal
          (((1 + (L + 1) / c) ^ q *
            ((2 * u) * ∏ _j ∈ (Finset.univ.erase i), (2 * L + 1))) *
              (2 * (2 * u) / c)) := hraw
    _ = ∑ i : Fin d, ENNReal.ofReal (K i * u ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      dsimp [K]
      ring
    _ = ENNReal.ofReal (∑ i : Fin d, K i * u ^ 2) := by
      symm
      exact ENNReal.ofReal_sum_of_nonneg fun i _ ↦
        mul_nonneg (hK i) (sq_nonneg u)
    _ = ENNReal.ofReal ((∑ i : Fin d, K i) * u ^ 2) := by
      rw [Finset.sum_mul]
    _ ≤ ENNReal.ofReal (C * u ^ 2) := by
      apply ENNReal.ofReal_le_ofReal
      dsimp [C]
      nlinarith [sq_nonneg u]

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
