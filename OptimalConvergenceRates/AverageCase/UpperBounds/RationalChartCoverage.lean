import OptimalConvergenceRates.AverageCase.UpperBounds.RationalChartGeometry

/-!
# Coverage by the two inner rational charts

The inverse formulas show that every unit sphere point belongs to the closed unit-coordinate
ball of one of the two stereographic charts.
-/

open Finset
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan

/-- The inverse coordinate formula on the hemisphere selected by `sign`. -/
def stereographicInverse {d : ℕ} (sign : ℝ) (x : Fin (d + 1) → ℝ) : Fin d → ℝ :=
  fun i ↦ x i.castSucc / (1 + sign * x (Fin.last d))

theorem sum_sq_eq_one_of_euclideanNorm_eq_one {n : ℕ} {x : Fin n → ℝ}
    (hx : euclideanNorm x = 1) : ∑ i, x i ^ 2 = 1 := by
  have hnonneg : 0 ≤ ∑ i, x i ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsqrt := Real.sq_sqrt hnonneg
  unfold euclideanNorm at hx
  rw [hx] at hsqrt
  simpa using hsqrt.symm

theorem inverseDenominator_pos {d : ℕ} {sign : ℝ} {x : Fin (d + 1) → ℝ}
    (hhemisphere : 0 ≤ sign * x (Fin.last d)) :
    0 < 1 + sign * x (Fin.last d) := by
  linarith

theorem sum_sq_stereographicInverse {d : ℕ} {sign : ℝ}
    {x : Fin (d + 1) → ℝ} (hx : euclideanNorm x = 1) :
    ∑ i, stereographicInverse sign x i ^ 2 =
      (1 - x (Fin.last d) ^ 2) / (1 + sign * x (Fin.last d)) ^ 2 := by
  have hsphere := sum_sq_eq_one_of_euclideanNorm_eq_one hx
  rw [Fin.sum_univ_castSucc] at hsphere
  unfold stereographicInverse
  simp_rw [div_pow]
  rw [← sum_div]
  congr 1
  linarith

theorem chartDenominator_stereographicInverse {d : ℕ} {sign : ℝ}
    (hsign : sign ^ 2 = 1) {x : Fin (d + 1) → ℝ}
    (hx : euclideanNorm x = 1) (hhemisphere : 0 ≤ sign * x (Fin.last d)) :
    chartDenominator (stereographicInverse sign x) =
      2 / (1 + sign * x (Fin.last d)) := by
  rw [chartDenominator, sum_sq_stereographicInverse (sign := sign) hx]
  have hden : 1 + sign * x (Fin.last d) ≠ 0 :=
    ne_of_gt (inverseDenominator_pos hhemisphere)
  have hden' : 1 + x (Fin.last d) * sign ≠ 0 := by
    simpa [mul_comm] using hden
  field_simp [hden']
  ring_nf
  nlinarith [hsign]

theorem stereographic_stereographicInverse {d : ℕ} {sign : ℝ}
    (hsign : sign ^ 2 = 1) {x : Fin (d + 1) → ℝ}
    (hx : euclideanNorm x = 1) (hhemisphere : 0 ≤ sign * x (Fin.last d)) :
    stereographic sign (stereographicInverse sign x) = x := by
  funext i
  by_cases hi : i.val < d
  · have hden : 1 + sign * x (Fin.last d) ≠ 0 :=
      ne_of_gt (inverseDenominator_pos hhemisphere)
    simp only [stereographic, hi, dite_eq_left, stereographicInverse]
    rw [chartDenominator_stereographicInverse hsign hx hhemisphere]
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
      chartDenominator_stereographicInverse hsign hx hhemisphere]
    have hden : 1 + sign * x (Fin.last d) ≠ 0 :=
      ne_of_gt (inverseDenominator_pos hhemisphere)
    field_simp [hden]
    ring_nf
    have hsign3 : sign ^ 3 = sign := by
      rw [pow_succ, hsign, one_mul]
    rw [hsign, hsign3]
    ring

theorem euclideanNorm_stereographicInverse_le_one {d : ℕ} {sign : ℝ}
    {x : Fin (d + 1) → ℝ}
    (hx : euclideanNorm x = 1) (hhemisphere : 0 ≤ sign * x (Fin.last d)) :
    euclideanNorm (stereographicInverse sign x) ≤ 1 := by
  have hsum := sum_sq_stereographicInverse (sign := sign) hx
  have hden : 0 < 1 + sign * x (Fin.last d) := inverseDenominator_pos hhemisphere
  have hsum_le : ∑ i, stereographicInverse sign x i ^ 2 ≤ 1 := by
    rw [hsum]
    rw [div_le_one (sq_pos_of_pos hden)]
    nlinarith [sq_nonneg (x (Fin.last d))]
  unfold euclideanNorm
  exact Real.sqrt_le_one.mpr hsum_le

/-- Every unit sphere point lies in the closed inner ball of one of the two charts. -/
theorem exists_inner_stereographic_preimage {d : ℕ} (x : Fin (d + 1) → ℝ)
    (hx : euclideanNorm x = 1) :
    (∃ u : Fin d → ℝ, euclideanNorm u ≤ 1 ∧ stereographic 1 u = x) ∨
      (∃ u : Fin d → ℝ, euclideanNorm u ≤ 1 ∧ stereographic (-1) u = x) := by
  by_cases hlast : 0 ≤ x (Fin.last d)
  · left
    refine ⟨stereographicInverse 1 x, ?_, ?_⟩
    · exact euclideanNorm_stereographicInverse_le_one hx (by simpa using hlast)
    · exact stereographic_stereographicInverse (by norm_num) hx (by simpa using hlast)
  · right
    have hneg : 0 ≤ (-1 : ℝ) * x (Fin.last d) := by simp; linarith
    refine ⟨stereographicInverse (-1) x, ?_, ?_⟩
    · exact euclideanNorm_stereographicInverse_le_one hx hneg
    · exact stereographic_stereographicInverse (by norm_num) hx hneg

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
