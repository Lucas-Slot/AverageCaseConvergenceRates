import OptimalConvergenceRates.AverageCase.UpperBounds.ChartLocalMinimaOuterSeparation

/-!
# A canonical bounded rational chart for each sphere point

The sign is selected by the last coordinate.  Consequently the chosen inverse coordinate lies
in the closed inner chart ball, and the chart reconstructs the original sphere point.  Making
this choice intrinsic prevents double-counting points on the overlap of the two rational charts.
-/

open MvPolynomial Finset Set
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

open Kostlan SphereBallTransfers

def preferredChartSign {d : ℕ} (x : Fin (d + 1) → ℝ) : ℝ :=
  if 0 ≤ x (Fin.last d) then 1 else -1

def preferredChartCoordinate {d : ℕ} (x : Fin (d + 1) → ℝ) : Fin d → ℝ :=
  stereographicInverse (preferredChartSign x) x

@[simp] theorem preferredChartSign_sq {d : ℕ} (x : Fin (d + 1) → ℝ) :
    preferredChartSign x ^ 2 = 1 := by
  unfold preferredChartSign
  split_ifs <;> norm_num

theorem preferredChartSign_mul_last_nonneg {d : ℕ} (x : Fin (d + 1) → ℝ) :
    0 ≤ preferredChartSign x * x (Fin.last d) := by
  unfold preferredChartSign
  split_ifs with h
  · simpa using h
  · simp
    linarith

theorem euclideanNorm_eq_one_of_mem_sphereSet {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ sphereSet n) : euclideanNorm x = 1 := by
  have hxsum : ∑ i, x i ^ 2 = 1 := by
    simpa only [sphereSet, sphereQuadratic, map_sum, map_pow, eval_X,
      Set.mem_ofPred_eq] using hx
  unfold euclideanNorm
  rw [hxsum]
  norm_num

theorem preferredChartCoordinate_le_one {d : ℕ} {x : Fin (d + 1) → ℝ}
    (hx : x ∈ sphereSet (d + 1)) :
    euclideanNorm (preferredChartCoordinate x) ≤ 1 := by
  exact euclideanNorm_stereographicInverse_le_one
    (euclideanNorm_eq_one_of_mem_sphereSet hx)
    (preferredChartSign_mul_last_nonneg x)

theorem stereographic_preferredChartCoordinate {d : ℕ} {x : Fin (d + 1) → ℝ}
    (hx : x ∈ sphereSet (d + 1)) :
    stereographic (preferredChartSign x) (preferredChartCoordinate x) = x := by
  exact stereographic_stereographicInverse (preferredChartSign_sq x)
    (euclideanNorm_eq_one_of_mem_sphereSet hx)
    (preferredChartSign_mul_last_nonneg x)

theorem preferredChartSign_eq_one_of_last_nonneg {d : ℕ} {x : Fin (d + 1) → ℝ}
    (hx : 0 ≤ x (Fin.last d)) : preferredChartSign x = 1 := by
  simp [preferredChartSign, hx]

theorem preferredChartSign_eq_neg_one_of_last_neg {d : ℕ} {x : Fin (d + 1) → ℝ}
    (hx : x (Fin.last d) < 0) : preferredChartSign x = -1 := by
  simp [preferredChartSign, not_le_of_gt hx]

end OptimalConvergenceRates.AverageCase.UpperBounds
