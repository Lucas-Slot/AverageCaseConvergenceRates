import Mathlib.Analysis.InnerProductSpace.Basic
import OptimalConvergenceRates.AverageCase.UpperBounds.FactorVector

/-!
# Dimension-free Euclidean scalarization

To bound a finite vector error it is enough to bound every unit scalar projection. At a
nonzero error vector, testing against its own normalized direction recovers its norm exactly,
so no factor depending on the number of coordinates appears.
-/

open scoped InnerProductSpace

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

/-- Uniform control of all unit scalar projections controls the vector norm with the same
constant. -/
theorem norm_le_of_abs_real_inner_le {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : E) {delta : ℝ}
    (h : ∀ a : E, ‖a‖ ≤ 1 → abs (⟪a, v⟫_ℝ) ≤ delta) : ‖v‖ ≤ delta := by
  by_cases hv : v = 0
  · subst v
    simpa using h 0 (by simp)
  · let a : E := ‖v‖⁻¹ • v
    have hvnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have ha : ‖a‖ = 1 := by
      simp [a, norm_smul, hvnorm]
    have hav : ⟪a, v⟫_ℝ = ‖v‖ := by
      simp only [a, real_inner_smul_left]
      rw [real_inner_self_eq_norm_sq]
      field_simp
    simpa [hav, abs_of_nonneg (norm_nonneg v)] using h a ha.le

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
