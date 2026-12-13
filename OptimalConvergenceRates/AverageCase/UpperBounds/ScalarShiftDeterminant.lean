import OptimalConvergenceRates.AverageCase.UpperBounds.ScalarShiftSpectral

/-!
# Determinant-weighted scalar shifts

Pointwise spectral bounds used to obtain the quadratic small-window estimate while retaining the
Jacobian determinant in the regular-zero detector.
-/

open Matrix Finset Polynomial
open scoped BigOperators Real

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

/-- The absolute determinant of a Hermitian scalar shift is the product of the absolute shifted
eigenvalues of the unshifted matrix. -/
lemma abs_det_scalarShift_eq_prod_abs_eigenvalues {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) (r : ℝ) :
    |(M - r • (1 : Matrix (Fin d) (Fin d) ℝ)).det| =
      ∏ i, |hM.eigenvalues i - r| := by
  have hchar := congrArg (fun P : ℝ[X] ↦ P.eval r) hM.charpoly_eq
  rw [Matrix.eval_charpoly] at hchar
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C] at hchar
  have hneg : M - r • (1 : Matrix (Fin d) (Fin d) ℝ) =
      -(Matrix.scalar (Fin d) r - M) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hneg, Matrix.det_neg, hchar, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, Finset.abs_prod]
  apply Finset.prod_congr rfl
  intro i _
  exact abs_sub_comm r (hM.eigenvalues i)

/-- A scalar window around one eigenvalue also controls the scalar itself, provided all
eigenvalues have a common absolute bound. -/
lemma abs_le_of_mem_scalarWindow {d : ℕ} (a : Fin d → ℝ) {i : Fin d}
    {c u L z : ℝ} (hc : 0 < c) (hu : u ≤ 1) (hL : ∀ j, |a j| ≤ L)
    (hz : |a i - c * z| ≤ u) :
    |z| ≤ (L + 1) / c := by
  have hcz : |c * z| ≤ L + u := by
    calc
      |c * z| = |a i - (a i - c * z)| := by ring_nf
      _ ≤ |a i| + |a i - c * z| := abs_sub _ _
      _ ≤ L + u := add_le_add (hL i) hz
  rw [abs_mul, abs_of_pos hc] at hcz
  rw [le_div_iff₀ hc]
  simpa [mul_comm] using hcz.trans
    (by simpa [add_comm] using add_le_add_left hu L)

/-- On one spectral window, the determinant product gains one factor `u`; every other factor is
bounded uniformly by `2L+1`. -/
lemma prod_abs_shift_le_on_scalarWindow {d : ℕ} (a : Fin d → ℝ) {i : Fin d}
    {c u L z : ℝ} (hc : 0 < c) (hu_nonneg : 0 ≤ u) (hu_one : u ≤ 1)
    (hL : ∀ j, |a j| ≤ L) (hz : |a i - c * z| ≤ u) :
    (∏ j, |a j - c * z|) ≤
      u * ∏ _j ∈ (Finset.univ.erase i), (2 * L + 1) := by
  have hzabs : |z| ≤ (L + 1) / c := abs_le_of_mem_scalarWindow a hc hu_one hL hz
  have hgap (j : Fin d) : |a j - c * z| ≤ 2 * L + 1 := by
    calc
      |a j - c * z| ≤ |a j| + |c * z| := abs_sub _ _
      _ ≤ L + c * |z| := by
        rw [abs_mul, abs_of_pos hc]
        exact add_le_add (hL j) le_rfl
      _ ≤ L + c * ((L + 1) / c) := by
        simpa [add_comm] using add_le_add_left
          (mul_le_mul_of_nonneg_left hzabs hc.le) L
      _ = 2 * L + 1 := by field_simp; ring
  rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ |a j - c * z|)
    (Finset.mem_univ i)]
  apply mul_le_mul hz
  · exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ hgap j
  · exact Finset.prod_nonneg fun _ _ ↦ abs_nonneg _
  · exact hu_nonneg

/-- The weighted determinant integrand has a uniform `u` factor on each scalar window. -/
lemma weighted_prod_abs_shift_le_on_scalarWindow {d q : ℕ} (a : Fin d → ℝ) {i : Fin d}
    {c u L z : ℝ} (hc : 0 < c) (hu_nonneg : 0 ≤ u) (hu_one : u ≤ 1)
    (hL_nonneg : 0 ≤ L) (hL : ∀ j, |a j| ≤ L) (hz : |a i - c * z| ≤ u) :
    (1 + |z|) ^ q * (∏ j, |a j - c * z|) ≤
      (1 + (L + 1) / c) ^ q *
        (u * ∏ _j ∈ (Finset.univ.erase i), (2 * L + 1)) := by
  have hzabs : |z| ≤ (L + 1) / c := abs_le_of_mem_scalarWindow a hc hu_one hL hz
  apply mul_le_mul
  · exact (by simpa [add_comm] using
        pow_le_pow_left₀ (by positivity) (add_le_add_left hzabs 1) q)
  · exact prod_abs_shift_le_on_scalarWindow a hc hu_nonneg hu_one hL hz
  · exact Finset.prod_nonneg fun _ _ ↦ abs_nonneg _
  · exact pow_nonneg (by positivity) q

/-- Matrix form of the preceding pointwise estimate. -/
theorem weighted_abs_det_scalarShift_le_on_eigenvalueWindow {d q : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) {i : Fin d}
    {c u L z : ℝ} (hc : 0 < c) (hu_nonneg : 0 ≤ u) (hu_one : u ≤ 1)
    (hL_nonneg : 0 ≤ L) (hL : ∀ j, |hM.eigenvalues j| ≤ L)
    (hz : |hM.eigenvalues i - c * z| ≤ u) :
    (1 + |z|) ^ q * |(M - (c * z) • (1 : Matrix (Fin d) (Fin d) ℝ)).det| ≤
      (1 + (L + 1) / c) ^ q *
        (u * ∏ _j ∈ (Finset.univ.erase i), (2 * L + 1)) := by
  rw [abs_det_scalarShift_eq_prod_abs_eigenvalues hM]
  exact weighted_prod_abs_shift_le_on_scalarWindow hM.eigenvalues hc hu_nonneg hu_one
    hL_nonneg hL hz

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
