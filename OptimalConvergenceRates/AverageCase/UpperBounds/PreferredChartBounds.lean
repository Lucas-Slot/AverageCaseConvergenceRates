import OptimalConvergenceRates.AverageCase.UpperBounds.PreferredChart

/-!
# Uniform inverse-chart bounds near a preferred hemisphere

On the preferred hemisphere the rational-chart denominator is at least one.  A sphere point
within sup-distance `1/4` therefore remains in the same outer chart, and inverse coordinates
are uniformly Lipschitz there.
-/

open Finset Set Metric
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

open Kostlan

private theorem abs_sign_eq_one {sign : ℝ} (hsign : sign ^ 2 = 1) :
    |sign| = 1 := by
  rcases sq_eq_one_iff.mp hsign with rfl | rfl <;> norm_num

theorem inverseDenominator_bounds_near_hemisphere {d : ℕ} {sign : ℝ}
    (hsign : sign ^ 2 = 1) {x y : Fin (d + 1) → ℝ}
    (hx : euclideanNorm x = 1) (hy : euclideanNorm y = 1)
    (hxhemi : 0 ≤ sign * x (Fin.last d))
    (hxy : ‖y - x‖ ≤ 1 / 4) :
    1 ≤ 1 + sign * x (Fin.last d) ∧
      1 + sign * x (Fin.last d) ≤ 2 ∧
      3 / 4 ≤ 1 + sign * y (Fin.last d) := by
  have hxnorm : ‖x‖ ≤ 1 := norm_le_one_of_euclideanNorm_eq_one hx
  have hylast : |y (Fin.last d) - x (Fin.last d)| ≤ ‖y - x‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (y - x) (Fin.last d)
  have hxlast : |x (Fin.last d)| ≤ 1 := by
    exact (by simpa [Real.norm_eq_abs] using
      (norm_le_pi_norm x (Fin.last d)).trans hxnorm)
  have hsignabs : |sign| = 1 := abs_sign_eq_one hsign
  have hchange : |sign * (y (Fin.last d) - x (Fin.last d))| ≤ 1 / 4 := by
    rw [abs_mul, hsignabs, one_mul]
    exact hylast.trans hxy
  have hsignxle : sign * x (Fin.last d) ≤ 1 := by
    calc
      sign * x (Fin.last d) ≤ |sign * x (Fin.last d)| := le_abs_self _
      _ = |x (Fin.last d)| := by rw [abs_mul, hsignabs, one_mul]
      _ ≤ 1 := hxlast
  have hydecomp : sign * y (Fin.last d) =
      sign * x (Fin.last d) + sign * (y (Fin.last d) - x (Fin.last d)) := by ring
  constructor
  · linarith
  constructor
  · linarith
  · rw [hydecomp]
    have := neg_abs_le (sign * (y (Fin.last d) - x (Fin.last d)))
    linarith

theorem stereographicInverse_mem_outerBall_near_hemisphere {d : ℕ} {sign : ℝ}
    (hsign : sign ^ 2 = 1) {x y : Fin (d + 1) → ℝ}
    (hx : euclideanNorm x = 1) (hy : euclideanNorm y = 1)
    (hxhemi : 0 ≤ sign * x (Fin.last d))
    (hxy : ‖y - x‖ ≤ 1 / 4) :
    stereographicInverse sign y ∈ innerChartOuterBall d := by
  obtain ⟨_hxden, _hxdenUpper, hyden⟩ :=
    inverseDenominator_bounds_near_hemisphere hsign hx hy hxhemi hxy
  have hynorm : ‖y‖ ≤ 1 := norm_le_one_of_euclideanNorm_eq_one hy
  rw [innerChartOuterBall, mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)).2
  intro i
  change ‖y i.castSucc / (1 + sign * y (Fin.last d))‖ ≤ 2
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : 0 < 1 + sign * y (Fin.last d))]
  have hycoord : |y i.castSucc| ≤ 1 := by
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm y i.castSucc).trans hynorm
  apply (div_le_iff₀ (by linarith : 0 < 1 + sign * y (Fin.last d))).2
  nlinarith

theorem norm_stereographicInverse_sub_le_near_hemisphere {d : ℕ} {sign : ℝ}
    (hsign : sign ^ 2 = 1) {x y : Fin (d + 1) → ℝ}
    (hx : euclideanNorm x = 1) (hy : euclideanNorm y = 1)
    (hxhemi : 0 ≤ sign * x (Fin.last d))
    (hxy : ‖y - x‖ ≤ 1 / 4) :
    ‖stereographicInverse sign y - stereographicInverse sign x‖ ≤
      4 * ‖y - x‖ := by
  obtain ⟨hxden, hxdenUpper, hyden⟩ :=
    inverseDenominator_bounds_near_hemisphere hsign hx hy hxhemi hxy
  let ex : ℝ := 1 + sign * x (Fin.last d)
  let ey : ℝ := 1 + sign * y (Fin.last d)
  have hexpos : 0 < ex := by dsimp [ex]; linarith
  have heypos : 0 < ey := by dsimp [ey]; linarith
  have hdenprod : 3 / 4 ≤ ey * ex := by
    have hexone : 1 ≤ ex := by simpa [ex] using hxden
    have hey34 : 3 / 4 ≤ ey := by simpa [ey] using hyden
    nlinarith
  have hxnorm : ‖x‖ ≤ 1 := norm_le_one_of_euclideanNorm_eq_one hx
  have hsignabs : |sign| = 1 := abs_sign_eq_one hsign
  have hlast : |x (Fin.last d) - y (Fin.last d)| ≤ ‖y - x‖ := by
    have := norm_le_pi_norm (y - x) (Fin.last d)
    simpa [Real.norm_eq_abs, abs_sub_comm] using this
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (norm_nonneg _))).2
  intro i
  rw [Real.norm_eq_abs]
  change |y i.castSucc / ey - x i.castSucc / ex| ≤ 4 * ‖y - x‖
  have hformula : y i.castSucc / ey - x i.castSucc / ex =
      ((y i.castSucc - x i.castSucc) * ex +
        x i.castSucc * (ex - ey)) / (ey * ex) := by
    field_simp [ne_of_gt hexpos, ne_of_gt heypos]
    ring
  rw [hformula, abs_div, abs_of_pos (mul_pos heypos hexpos)]
  have hcoord : |y i.castSucc - x i.castSucc| ≤ ‖y - x‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (y - x) i.castSucc
  have hxcoord : |x i.castSucc| ≤ 1 := by
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm x i.castSucc).trans hxnorm
  have hexUpper : ex ≤ 2 := by simpa [ex] using hxdenUpper
  have hexnonneg : 0 ≤ ex := hexpos.le
  have hexey : |ex - ey| ≤ ‖y - x‖ := by
    have heq : ex - ey = sign * (x (Fin.last d) - y (Fin.last d)) := by
      dsimp [ex, ey]
      ring
    rw [heq, abs_mul, hsignabs, one_mul]
    exact hlast
  have hnum :
      |(y i.castSucc - x i.castSucc) * ex +
        x i.castSucc * (ex - ey)| ≤ 3 * ‖y - x‖ := by
    calc
      |(y i.castSucc - x i.castSucc) * ex +
          x i.castSucc * (ex - ey)| ≤
          |y i.castSucc - x i.castSucc| * |ex| +
            |x i.castSucc| * |ex - ey| := by
        simpa [abs_mul] using abs_add_le ((y i.castSucc - x i.castSucc) * ex)
          (x i.castSucc * (ex - ey))
      _ ≤ ‖y - x‖ * 2 + 1 * ‖y - x‖ := by
        gcongr
        simpa [abs_of_nonneg hexnonneg] using hexUpper
      _ = 3 * ‖y - x‖ := by ring
  apply (div_le_iff₀ (mul_pos heypos hexpos)).2
  calc
    |(y i.castSucc - x i.castSucc) * ex + x i.castSucc * (ex - ey)|
        ≤ 3 * ‖y - x‖ := hnum
    _ ≤ (4 * ‖y - x‖) * (ey * ex) := by
      have hδ : 0 ≤ ‖y - x‖ := norm_nonneg _
      calc
        3 * ‖y - x‖ = (4 * ‖y - x‖) * (3 / 4) := by ring
        _ ≤ (4 * ‖y - x‖) * (ey * ex) :=
          mul_le_mul_of_nonneg_left hdenprod (mul_nonneg (by norm_num) hδ)

end OptimalConvergenceRates.AverageCase.UpperBounds
