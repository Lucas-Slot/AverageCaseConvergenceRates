import Mathlib.Analysis.Calculus.MeanValue
import OptimalConvergenceRates.AverageCase.UpperBounds.IntrinsicLocalFactorization

/-!
# A global Lipschitz bound for the rational sphere charts

The chart differential is conformal in Euclidean norm.  Converting between the Euclidean and
ambient sup norms gives a coarse dimension-dependent Lipschitz bound, sufficient to turn an
ambient patch boundary into a positive chart-coordinate radius.
-/

open Finset Set

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

open Kostlan

theorem norm_stereographicDifferential_le {d : ℕ} (hd : 0 < d) {sign : ℝ}
    (hsign : sign ^ 2 = 1) (u : Fin d → ℝ) :
    ‖stereographicDifferential sign u‖ ≤ 2 * (d : ℝ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) (Nat.cast_nonneg d))
  intro w
  calc
    ‖stereographicDifferential sign u w‖ ≤
        euclideanNorm (stereographicDifferential sign u w) :=
      norm_le_euclideanNorm _
    _ = chartScale u * euclideanNorm w :=
      euclideanNorm_stereographicDifferential hsign u w
    _ ≤ 2 * ((d : ℝ) * ‖w‖) := by
      exact mul_le_mul (chartScale_le_two u)
        (euclideanNorm_le_card_mul_norm hd w) (Real.sqrt_nonneg _)
        (by norm_num)
    _ = (2 * (d : ℝ)) * ‖w‖ := by ring

theorem norm_stereographic_sub_le {d : ℕ} (hd : 0 < d) {sign : ℝ}
    (hsign : sign ^ 2 = 1) (u v : Fin d → ℝ) :
    ‖stereographic sign v - stereographic sign u‖ ≤
      2 * (d : ℝ) * ‖v - u‖ := by
  have hdiff : ∀ w : Fin d → ℝ, DifferentiableAt ℝ (stereographic sign) w :=
    fun w ↦ (hasFDerivAt_stereographic sign w).differentiableAt
  have hbound : ∀ w : Fin d → ℝ,
      ‖fderiv ℝ (stereographic sign) w‖ ≤ 2 * (d : ℝ) :=
    fun w ↦ norm_stereographicDifferential_le hd hsign w
  simpa [mul_assoc] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (s := Set.univ) (x := u) (y := v) (C := 2 * (d : ℝ))
    (fun w _hw ↦ hdiff w) (fun w _hw ↦ hbound w)
    (Set.mem_univ u) (Set.mem_univ v)

theorem norm_chartCoordinate_sub_lower_of_stereographic_eq {d : ℕ}
    (hd : 0 < d) {sign : ℝ} (hsign : sign ^ 2 = 1)
    {u v : Fin d → ℝ} {x p : Fin (d + 1) → ℝ}
    (hx : stereographic sign v = x) (hp : stereographic sign u = p) :
    ‖x - p‖ / (2 * (d : ℝ)) ≤ ‖v - u‖ := by
  have hden : 0 < 2 * (d : ℝ) := mul_pos (by norm_num) (Nat.cast_pos.mpr hd)
  rw [div_le_iff₀ hden]
  rw [← hx, ← hp]
  simpa [mul_comm] using norm_stereographic_sub_le hd hsign u v

end OptimalConvergenceRates.AverageCase.UpperBounds
