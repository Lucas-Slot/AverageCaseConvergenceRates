import OptimalConvergenceRates.AverageCase.UpperBounds.PreferredChartBounds

/-!
# Rational-chart inverse away from the omitted pole

The inverse formula reconstructs a sphere point whenever its denominator is nonzero.  The
hemisphere condition used by the chart-cover theorem is sufficient for this, but is not
necessary; nearby points can cross the equator while remaining uniformly away from the pole.
-/

open Finset
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

open Kostlan

theorem chartDenominator_stereographicInverse_of_ne {d : ℕ} {sign : ℝ}
    (hsign : sign ^ 2 = 1) {x : Fin (d + 1) → ℝ}
    (hx : euclideanNorm x = 1)
    (hden : 1 + sign * x (Fin.last d) ≠ 0) :
    chartDenominator (stereographicInverse sign x) =
      2 / (1 + sign * x (Fin.last d)) := by
  rw [chartDenominator, sum_sq_stereographicInverse (sign := sign) hx]
  have hden' : 1 + x (Fin.last d) * sign ≠ 0 := by
    simpa [mul_comm] using hden
  field_simp [hden']
  ring_nf
  nlinarith [hsign]

theorem stereographic_stereographicInverse_of_ne {d : ℕ} {sign : ℝ}
    (hsign : sign ^ 2 = 1) {x : Fin (d + 1) → ℝ}
    (hx : euclideanNorm x = 1)
    (hden : 1 + sign * x (Fin.last d) ≠ 0) :
    stereographic sign (stereographicInverse sign x) = x := by
  funext i
  by_cases hi : i.val < d
  · simp only [stereographic, hi, dite_eq_left, stereographicInverse]
    rw [chartDenominator_stereographicInverse_of_ne hsign hx hden]
    field_simp
    have hind : (⟨i.val, hi⟩ : Fin d).castSucc = i := by
      apply Fin.ext
      rfl
    rw [hind]
  · have hilast : i = Fin.last d := by
      apply Fin.eq_of_val_eq
      simp only [Fin.last, Fin.val_mk]
      omega
    subst i
    simp only [stereographic_last]
    rw [sum_sq_stereographicInverse (sign := sign) hx,
      chartDenominator_stereographicInverse_of_ne hsign hx hden]
    field_simp [hden]
    ring_nf
    have hsign3 : sign ^ 3 = sign := by
      rw [pow_succ, hsign, one_mul]
    rw [hsign, hsign3]
    ring

end OptimalConvergenceRates.AverageCase.UpperBounds
