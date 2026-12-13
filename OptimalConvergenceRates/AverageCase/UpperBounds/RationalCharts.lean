/-
  Rational charts used by the average-case upper-bound argument.
-/
import OptimalConvergenceRates.AverageCase.Kostlan

open Finset
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

/-- The common positive denominator in the two rational sphere charts. -/
def chartDenominator {d : ℕ} (u : Fin d → ℝ) : ℝ :=
  1 + ∑ i, u i ^ 2

/-- Conformal scale of stereographic coordinates. -/
def chartScale {d : ℕ} (u : Fin d → ℝ) : ℝ :=
  2 / chartDenominator u

/-- The two stereographic charts, selected by `sign = 1` and `sign = -1`. -/
def stereographic {d : ℕ} (sign : ℝ) (u : Fin d → ℝ) : Fin (d + 1) → ℝ :=
  fun i ↦ if h : i.val < d then
    2 * u ⟨i.val, h⟩ / chartDenominator u
  else
    sign * (1 - ∑ j, u j ^ 2) / chartDenominator u

theorem chartDenominator_pos {d : ℕ} (u : Fin d → ℝ) :
    0 < chartDenominator u := by
  unfold chartDenominator
  positivity

theorem chartScale_pos {d : ℕ} (u : Fin d → ℝ) : 0 < chartScale u := by
  exact div_pos (by norm_num) (chartDenominator_pos u)

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
