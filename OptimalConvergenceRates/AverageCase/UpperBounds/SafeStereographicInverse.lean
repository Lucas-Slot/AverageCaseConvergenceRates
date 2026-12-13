import OptimalConvergenceRates.AverageCase.UpperBounds.SpherePatchCutoffs
import OptimalConvergenceRates.AverageCase.UpperBounds.ScaledScalarFunctions

/-!
# A globally smooth rational-chart inverse

The ordinary inverse chart has a pole at the omitted sphere point.  Replacing its denominator
by the existing smooth positive floor gives a globally smooth ambient map.  It agrees with the
ordinary inverse whenever the chart denominator is at least `1/2`, in particular throughout
the small preferred-chart patches.
-/

open Finset Set

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

/-- Globally smooth ambient extension of the rational inverse chart. -/
def safeStereographicInverse {d : ℕ} (sign : ℝ)
    (x : Fin (d + 1) → ℝ) : Fin d → ℝ :=
  fun i ↦ x i.castSucc * safeReciprocal (1 / 4)
    (1 + sign * x (Fin.last d))

theorem safeStereographicInverse_contDiff {d : ℕ} (sign : ℝ) (q : ℕ) :
    ContDiff ℝ q (safeStereographicInverse (d := d) sign) := by
  rw [contDiff_pi]
  intro i
  unfold safeStereographicInverse
  apply ContDiff.mul
  · fun_prop
  · apply (safeReciprocal_contDiff (by norm_num : (0 : ℝ) < 1 / 4) q).comp
    fun_prop

theorem safeStereographicInverse_eq {d : ℕ} {sign : ℝ}
    {x : Fin (d + 1) → ℝ}
    (hden : 1 / 2 ≤ 1 + sign * x (Fin.last d)) :
    safeStereographicInverse sign x = stereographicInverse sign x := by
  funext i
  unfold safeStereographicInverse stereographicInverse
  rw [safeReciprocal_eq_inv (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num at hden ⊢; exact hden)]
  rw [div_eq_mul_inv]

theorem safeStereographicInverse_eq_near_hemisphere {d : ℕ} {sign : ℝ}
    (hsign : sign ^ 2 = 1) {p x : Fin (d + 1) → ℝ}
    (hp : Kostlan.euclideanNorm p = 1) (hx : Kostlan.euclideanNorm x = 1)
    (hphemi : 0 ≤ sign * p (Fin.last d))
    (hpx : ‖x - p‖ ≤ 1 / 4) :
    safeStereographicInverse sign x = stereographicInverse sign x := by
  obtain ⟨_hpden, _hpdenUpper, hxden⟩ :=
    inverseDenominator_bounds_near_hemisphere hsign hp hx hphemi hpx
  apply safeStereographicInverse_eq
  linarith

end OptimalConvergenceRates.AverageCase.UpperBounds
