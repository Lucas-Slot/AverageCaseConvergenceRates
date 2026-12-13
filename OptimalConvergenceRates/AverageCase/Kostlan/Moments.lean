/-
  First-moment facts for the shared Kostlan radius.
-/
import OptimalConvergenceRates.AverageCase.Kostlan.LawEquivalence

open MeasureTheory

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace Kostlan

theorem Form.bwNorm_eq_norm_formToStandard {n D : ℕ} (G : Form n D) :
    G.bwNorm = ‖formToStandard G‖ := by
  rw [← bwNorm_standardToForm (formToStandard G), standardToForm_formToStandard]

/-- The Bombieri--Weyl radius has a finite first moment under every finite-dimensional
Kostlan law. -/
theorem integrable_bwNorm (n D : ℕ) :
    Integrable (Form.bwNorm : Form n D → ℝ) (law n D) := by
  rw [← lawFromStandard_eq_law]
  unfold lawFromStandard
  apply (integrable_map_measure Form.measurable_bwNorm.aestronglyMeasurable
    measurable_standardToForm.aemeasurable).mpr
  have hid : Integrable (id : StandardCoeff n D → StandardCoeff n D) (standardLaw n D) :=
    ProbabilityTheory.IsGaussian.integrable_id
  simpa [Function.comp_def, bwNorm_standardToForm] using hid.norm

/-- The (finite) first moment of the Bombieri--Weyl radius. -/
def meanRadius (n D : ℕ) : ℝ :=
  ∫ G : Form n D, G.bwNorm ∂(law n D)

theorem meanRadius_nonneg (n D : ℕ) : 0 ≤ meanRadius n D := by
  exact integral_nonneg_of_ae <| ae_of_all _ fun G ↦ Form.bwNorm_nonneg G

end Kostlan
end AverageCase
end OptimalConvergenceRates

end
