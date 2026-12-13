import Mathlib.Probability.Distributions.Gaussian.Fernique
import OptimalConvergenceRates.AverageCase.Kostlan.Moments

/-!
# All finite Kostlan radius moments

The weighted small-Hessian argument needs the zeroth and fourth Bombieri--Weyl moments.  This
module records the more reusable fact that every natural power is integrable.
-/

open MeasureTheory

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace Kostlan

/-- Every natural power of the Bombieri--Weyl radius is integrable under the Kostlan law. -/
theorem integrable_bwNorm_pow (n D q : ℕ) :
    Integrable (fun G : Form n D ↦ G.bwNorm ^ q) (law n D) := by
  rw [← lawFromStandard_eq_law]
  unfold lawFromStandard
  apply (integrable_map_measure
    (Form.measurable_bwNorm.pow_const q).aestronglyMeasurable
    measurable_standardToForm.aemeasurable).mpr
  have hLp : MemLp (id : StandardCoeff n D → StandardCoeff n D) q (standardLaw n D) :=
    ProbabilityTheory.IsGaussian.memLp_id (standardLaw n D) q (by simp)
  simpa [Function.comp_def, bwNorm_standardToForm] using hLp.integrable_norm_pow'

/-- The nonnegative extended integral of every Kostlan radius power is finite. -/
theorem lintegral_bwNorm_pow_lt_top (n D q : ℕ) :
    (∫⁻ G : Form n D, ENNReal.ofReal (G.bwNorm ^ q) ∂(law n D)) < ⊤ := by
  have hint := integrable_bwNorm_pow n D q
  have hnonneg (G : Form n D) : 0 ≤ G.bwNorm ^ q := pow_nonneg (Form.bwNorm_nonneg G) q
  exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hnonneg)).mp
    hint.hasFiniteIntegral

end Kostlan
end AverageCase
end OptimalConvergenceRates

end
