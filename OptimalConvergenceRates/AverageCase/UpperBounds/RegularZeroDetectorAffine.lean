import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import OptimalConvergenceRates.AverageCase.UpperBounds.RegularZeroDetectorBox

/-!
# Affine volume scaling for regular-zero detector boxes

This isolates the exact measure calculation in the affine-box proof. Translation does not
change volume, scalar dilation contributes `|eta|^d`, and the linear image contributes the
absolute determinant. The reference cube then supplies a strictly positive constant depending
only on the coordinate dimension.
-/

open MeasureTheory Set
open scoped Pointwise

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

/-- Translate a scalar dilation of the image of a reference set under a linear map. -/
def detectorAffineSet {d : ℕ} (u₀ : Fin d → ℝ) (eta : ℝ)
    (L : (Fin d → ℝ) →ₗ[ℝ] Fin d → ℝ) (C : Set (Fin d → ℝ)) :
    Set (Fin d → ℝ) :=
  {u₀} + eta • (L '' C)

/-- Exact affine-volume formula for the detector box. -/
theorem volume_detectorAffineSet {d : ℕ} (u₀ : Fin d → ℝ) (eta : ℝ)
    (L : (Fin d → ℝ) →ₗ[ℝ] Fin d → ℝ) (C : Set (Fin d → ℝ)) :
    volume (detectorAffineSet u₀ eta L C) =
      ENNReal.ofReal |eta ^ d| * (ENNReal.ofReal |LinearMap.det L| * volume C) := by
  unfold detectorAffineSet
  rw [show volume ({u₀} + eta • (L '' C)) = volume (eta • (L '' C)) by
    simp only [image_add_left, measure_preimage_add, singleton_add]]
  rw [Measure.addHaar_smul, Measure.addHaar_image_linearMap]
  simp

/-- The Jacobian and inverse-linear-map factors cancel the affine-box volume exactly. -/
theorem normalized_volume_detectorAffineSet {d : ℕ} (u₀ : Fin d → ℝ)
    {eta delta : ℝ} (heta : 0 < eta) (hdelta : 0 < delta)
    (L : (Fin d → ℝ) →ₗ[ℝ] Fin d → ℝ) (C : Set (Fin d → ℝ))
    (hdet : |LinearMap.det L| = delta⁻¹) :
    ENNReal.ofReal (eta⁻¹ ^ d) *
        (ENNReal.ofReal (delta / 2) * volume (detectorAffineSet u₀ eta L C)) =
      ENNReal.ofReal (1 / 2 : ℝ) * volume C := by
  rw [volume_detectorAffineSet, abs_of_pos (pow_pos heta d), hdet]
  rw [ENNReal.ofReal_pow heta.le, ENNReal.ofReal_pow (inv_nonneg.mpr heta.le),
    ENNReal.ofReal_inv_of_pos heta, ENNReal.ofReal_inv_of_pos hdelta,
    ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
  have heta0 : ENNReal.ofReal eta ≠ 0 := by positivity
  have hetatop : ENNReal.ofReal eta ≠ ⊤ := ENNReal.ofReal_ne_top
  have hdelta0 : ENNReal.ofReal delta ≠ 0 := by positivity
  have hdeltatop : ENNReal.ofReal delta ≠ ⊤ := ENNReal.ofReal_ne_top
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ENNReal)⁻¹ := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [hhalf]
  simp only [div_eq_mul_inv, ENNReal.ofReal_ofNat]
  calc
    _ = ((ENNReal.ofReal eta)⁻¹ * ENNReal.ofReal eta) ^ d *
        ((ENNReal.ofReal delta)⁻¹ * ENNReal.ofReal delta) *
          (2 : ENNReal)⁻¹ * volume C := by ring_nf
    _ = (2 : ENNReal)⁻¹ * volume C := by
      rw [ENNReal.inv_mul_cancel heta0 hetatop,
        ENNReal.inv_mul_cancel hdelta0 hdeltatop]
      simp

/-- The marked affine set yields the dimension-only normalized lower bound. -/
theorem regularZeroDetector_lower_bound_of_affineSet {d : ℕ}
    (Z : (Fin d → ℝ) → (Fin d → ℝ))
    (jacobian minStretch : (Fin d → ℝ) → ℝ)
    (u₀ : Fin d → ℝ) {eta delta eps : ℝ} (heta : 0 < eta) (hdelta : 0 < delta)
    (L : (Fin d → ℝ) →ₗ[ℝ] Fin d → ℝ) (C : Set (Fin d → ℝ))
    (hdet : |LinearMap.det L| = delta⁻¹)
    (hmeas : MeasurableSet (detectorAffineSet u₀ eta L C))
    (houter : detectorAffineSet u₀ eta L C ⊆ {u | Kostlan.euclideanNorm u < 2})
    (hmark : ∀ u ∈ detectorAffineSet u₀ eta L C,
      Kostlan.euclideanNorm (Z u) < eta ∧ minStretch u < 8 * eps)
    (hjac : ∀ u ∈ detectorAffineSet u₀ eta L C, delta / 2 ≤ jacobian u) :
    ENNReal.ofReal (1 / 2 : ℝ) * volume C ≤
      regularZeroDetector Z jacobian minStretch eta eps := by
  rw [← normalized_volume_detectorAffineSet u₀ heta hdelta L C hdet]
  exact regularZeroDetector_lower_bound_of_set Z jacobian minStretch eta eps (delta / 2)
    (detectorAffineSet u₀ eta L C) hmeas houter hmark hjac

/-- The centered open cube used in the elementary regular-zero detector argument. -/
def detectorReferenceCube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun _ ↦
    Set.Ioo (-((4 * (d : ℝ))⁻¹)) ((4 * (d : ℝ))⁻¹)

theorem measurableSet_detectorReferenceCube (d : ℕ) :
    MeasurableSet (detectorReferenceCube d) := by
  exact MeasurableSet.pi Set.countable_univ fun _ _ ↦ measurableSet_Ioo

theorem volume_detectorReferenceCube (d : ℕ) :
    volume (detectorReferenceCube d) =
      ENNReal.ofReal (2 * (4 * (d : ℝ))⁻¹) ^ d := by
  rw [detectorReferenceCube, Real.volume_pi_Ioo]
  simp only [sub_neg_eq_add, Finset.prod_const]
  rw [Finset.card_univ, Fintype.card_fin]
  congr 1
  ring_nf

theorem volume_detectorReferenceCube_pos {d : ℕ} (hd : 0 < d) :
    0 < volume (detectorReferenceCube d) := by
  rw [volume_detectorReferenceCube]
  have hdreal : (0 : ℝ) < d := by exact_mod_cast hd
  positivity

theorem volume_detectorReferenceCube_ne_top (d : ℕ) :
    volume (detectorReferenceCube d) ≠ ⊤ := by
  rw [volume_detectorReferenceCube]
  exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top

/-- A positive real detector constant depending only on the coordinate dimension. -/
def detectorReferenceConstant (d : ℕ) : ℝ :=
  (ENNReal.ofReal (1 / 2 : ℝ) * volume (detectorReferenceCube d)).toReal

theorem detectorReferenceConstant_pos {d : ℕ} (hd : 0 < d) :
    0 < detectorReferenceConstant d := by
  unfold detectorReferenceConstant
  apply ENNReal.toReal_pos
  · exact mul_ne_zero (by norm_num) (ne_of_gt (volume_detectorReferenceCube_pos hd))
  · exact ENNReal.mul_ne_top (by simp) (volume_detectorReferenceCube_ne_top d)

theorem ofReal_detectorReferenceConstant (d : ℕ) :
    ENNReal.ofReal (detectorReferenceConstant d) =
      ENNReal.ofReal (1 / 2 : ℝ) * volume (detectorReferenceCube d) := by
  unfold detectorReferenceConstant
  rw [ENNReal.ofReal_toReal]
  exact ENNReal.mul_ne_top (by simp) (volume_detectorReferenceCube_ne_top d)

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
