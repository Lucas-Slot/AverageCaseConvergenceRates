import OptimalConvergenceRates.AverageCase.UpperBounds.ScalarShiftIntegral

/-!
Finite spectral-union bounds for the determinant-weighted small-stretch event.
-/

open Matrix MeasureTheory Set Finset
open scoped BigOperators ENNReal Real

noncomputable section
namespace OptimalConvergenceRates.AverageCase.UpperBounds

/-- Matrix version of the one-window determinant-weighted Gaussian integral. -/
theorem lintegral_weighted_abs_det_scalarWindow_le {d q : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) {i : Fin d}
    {c u L : ℝ} (hc : 0 < c) (hu : 0 ≤ u) (hu_one : u ≤ 1) (hL_nonneg : 0 ≤ L)
    (hL : ∀ j, |hM.eigenvalues j| ≤ L) :
    ∫⁻ z in {z | |hM.eigenvalues i - c * z| ≤ u},
        ENNReal.ofReal
          ((1 + |z|) ^ q * |(M - (c * z) • (1 : Matrix (Fin d) (Fin d) ℝ)).det|)
        ∂(ProbabilityTheory.gaussianReal 0 1) ≤
      ENNReal.ofReal
        (((1 + (L + 1) / c) ^ q *
          (u * ∏ _j ∈ (Finset.univ.erase i), (2 * L + 1))) * (2 * u / c)) := by
  simp_rw [abs_det_scalarShift_eq_prod_abs_eigenvalues hM]
  exact lintegral_weighted_prod_abs_shift_scalarWindow_le hM.eigenvalues hc hu hu_one
    hL_nonneg hL

/-- The full determinant-weighted small-stretch integral is bounded by the finite sum of the
quadratic one-window estimates. The harmless restriction `u ≤ 1/2` accommodates the factor-two
window in the deterministic spectral reduction. -/
theorem lintegral_weighted_abs_det_smallStretch_le {d q : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian)
    {c u L : ℝ} (hc : 0 < c) (hu : 0 < u) (hu_half : u ≤ 1 / 2)
    (hL_nonneg : 0 ≤ L) (hL : ∀ j, |hM.eigenvalues j| ≤ L) :
    ∫⁻ z in
        {z | HasSmallStretch (M - (c * z) • (1 : Matrix (Fin d) (Fin d) ℝ)) u},
        ENNReal.ofReal
          ((1 + |z|) ^ q * |(M - (c * z) • (1 : Matrix (Fin d) (Fin d) ℝ)).det|)
        ∂(ProbabilityTheory.gaussianReal 0 1) ≤
      ∑ i : Fin d, ENNReal.ofReal
        (((1 + (L + 1) / c) ^ q *
          ((2 * u) * ∏ _j ∈ (Finset.univ.erase i), (2 * L + 1))) *
            (2 * (2 * u) / c)) := by
  let f : ℝ → ENNReal := fun z ↦ ENNReal.ofReal
    ((1 + |z|) ^ q * |(M - (c * z) • (1 : Matrix (Fin d) (Fin d) ℝ)).det|)
  let W : Fin d → Set ℝ := fun i ↦ {z | |hM.eigenvalues i - c * z| ≤ 2 * u}
  have hsubset :
      {z | HasSmallStretch (M - (c * z) • (1 : Matrix (Fin d) (Fin d) ℝ)) u} ⊆
        ⋃ i, W i := by
    intro z hz
    obtain ⟨i, hi⟩ := hasSmallShiftedEigenvalue_two_mul_of_smallStretch hM c z u hu hz
    exact mem_iUnion.mpr ⟨i, hi⟩
  calc
    ∫⁻ z in
        {z | HasSmallStretch (M - (c * z) • (1 : Matrix (Fin d) (Fin d) ℝ)) u},
        f z ∂(ProbabilityTheory.gaussianReal 0 1)
        ≤ ∫⁻ z in ⋃ i, W i, f z ∂(ProbabilityTheory.gaussianReal 0 1) :=
      lintegral_mono_set hsubset
    _ ≤ ∑' i : Fin d,
        ∫⁻ z in W i, f z ∂(ProbabilityTheory.gaussianReal 0 1) :=
      lintegral_iUnion_le W f
    _ = ∑ i : Fin d,
        ∫⁻ z in W i, f z ∂(ProbabilityTheory.gaussianReal 0 1) := tsum_fintype _
    _ ≤ ∑ i : Fin d, ENNReal.ofReal
        (((1 + (L + 1) / c) ^ q *
          ((2 * u) * ∏ _j ∈ (Finset.univ.erase i), (2 * L + 1))) *
            (2 * (2 * u) / c)) := by
      apply Finset.sum_le_sum
      intro i _
      exact lintegral_weighted_abs_det_scalarWindow_le hM hc (by positivity)
        (by linarith) hL_nonneg hL

end OptimalConvergenceRates.AverageCase.UpperBounds
