import OptimalConvergenceRates.AverageCase.UpperBounds.RationalChartBounds

/-!
# Sphere geometry of the rational charts

The explicit stereographic formulas have unit Euclidean norm whenever the chart sign is
`1` or `-1`.  This records the basic algebraic fact needed before differentiating a
polynomial along either chart.
-/

open Finset
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

@[simp]
theorem stereographic_castSucc {d : ℕ} (sign : ℝ) (u : Fin d → ℝ) (i : Fin d) :
    stereographic sign u i.castSucc = 2 * u i / chartDenominator u := by
  simp [stereographic]

@[simp]
theorem stereographic_last {d : ℕ} (sign : ℝ) (u : Fin d → ℝ) :
    stereographic sign u (Fin.last d) =
      sign * (1 - ∑ i, u i ^ 2) / chartDenominator u := by
  simp [stereographic]

theorem sum_sq_stereographic {d : ℕ} {sign : ℝ} (hsign : sign ^ 2 = 1)
    (u : Fin d → ℝ) : ∑ i, stereographic sign u i ^ 2 = 1 := by
  let S : ℝ := ∑ i, u i ^ 2
  have hden : chartDenominator u = 1 + S := by rfl
  have hden_pos : 0 < 1 + S := hden ▸ chartDenominator_pos u
  have hfirst : ∑ i, (2 * u i / chartDenominator u) ^ 2 = 4 * S / (1 + S) ^ 2 := by
    rw [hden]
    simp_rw [div_pow]
    rw [← sum_div]
    congr 1
    simp only [mul_pow]
    norm_num
    rw [← Finset.mul_sum]
  rw [Fin.sum_univ_castSucc]
  simp only [stereographic_castSucc, stereographic_last]
  rw [hfirst, hden, div_pow, mul_pow, hsign, one_mul]
  field_simp
  ring

theorem euclideanNorm_stereographic {d : ℕ} {sign : ℝ} (hsign : sign ^ 2 = 1)
    (u : Fin d → ℝ) : Kostlan.euclideanNorm (stereographic sign u) = 1 := by
  unfold Kostlan.euclideanNorm
  rw [sum_sq_stereographic hsign]
  norm_num

@[simp]
theorem euclideanNorm_stereographic_pos {d : ℕ} (u : Fin d → ℝ) :
    Kostlan.euclideanNorm (stereographic 1 u) = 1 :=
  euclideanNorm_stereographic (by norm_num) u

@[simp]
theorem euclideanNorm_stereographic_neg {d : ℕ} (u : Fin d → ℝ) :
    Kostlan.euclideanNorm (stereographic (-1) u) = 1 :=
  euclideanNorm_stereographic (by norm_num) u

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
