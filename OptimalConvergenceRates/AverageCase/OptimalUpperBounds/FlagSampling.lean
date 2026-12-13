import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FlagBoxes
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Constructions.Pi

/-! Sampling the point and every frame column in ordinary Euclidean measure.
Only contamination from heavier rows into lighter columns requires a small tilt. -/

noncomputable section

open Set Metric Finset MeasureTheory
open scoped ENNReal
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

abbrev FlagAxis (h : ℕ) := Fin 2 ⊕ (Unit ⊕ Fin h)

def axisWeight {h : ℕ} (r a : ℝ) : FlagAxis h → ℝ
  | .inl _ => r
  | .inr (.inl _) => a
  | .inr (.inr _) => 1

def translationWidth {h : ℕ} (r a : ℝ) : FlagAxis h → ℝ
  | .inl _ => r
  | .inr (.inl _) => r^2/a
  | .inr (.inr _) => r^2

/-- Width of an entry in row `i` of column `j`. -/
def columnWidth {h : ℕ} (r a : ℝ) (j i : FlagAxis h) : ℝ :=
  match j, i with
  | .inl _, .inr (.inl _) => r/a
  | .inl _, .inr (.inr _) => r
  | .inr (.inl _), .inr (.inr _) => a
  | _, _ => 1

def samplingWidth {h : ℕ} (r a : ℝ) : Option (FlagAxis h) → FlagAxis h → ℝ
  | none => translationWidth r a
  | some j => columnWidth r a j

theorem flag_sampling_volume (h : ℕ) {r a c : ℝ} (hr : 0 ≤ r) (ha : 0 < a) (hc : 0 ≤ c) :
    let S := univ.pi (fun j : Option (FlagAxis h) ↦ rectangularBox (fun i ↦ c*samplingWidth r a j i))
    volume.real S = (2*c)^((h+4)*(h+3)) * (r^(6+4*h)*a^h/a^3) := by
  intro S
  have hw (j : Option (FlagAxis h)) (i : FlagAxis h) : 0 ≤ c*samplingWidth r a j i := by
    apply mul_nonneg hc
    cases j with
    | none => rcases i with _ | (_ | _) <;> simp [samplingWidth,translationWidth] <;> positivity
    | some j => rcases j with _ | (_ | _) <;> rcases i with _ | (_ | _) <;>
                  simp [samplingWidth,columnWidth] <;> positivity
  change (volume (Set.univ.pi _)).toReal = _
  rw [volume_pi_pi, ENNReal.toReal_prod]
  simp_rw [← measureReal_def, rectangularBox_volume _ (hw _), ← mul_assoc, prod_mul_distrib]
  simp only [prod_const, card_univ, ← pow_mul]
  have hcard : Fintype.card (FlagAxis h) = h+3 := by simp [FlagAxis]; omega
  rw [Fintype.card_option, hcard]
  rw [show (h+3)*(h+3+1) = (h+4)*(h+3) by ring]
  rw [← mul_pow]
  apply congrArg (fun t : ℝ ↦ (2*c)^((h+4)*(h+3)) * t)
  change (∏ j : Option (FlagAxis h), ∏ i : FlagAxis h, samplingWidth r a j i) = _
  simp [Fintype.prod_option, Fintype.prod_sum_type, samplingWidth, translationWidth, columnWidth,
    FlagAxis, pow_add, pow_mul, mul_pow]
  field_simp
  ring_nf

/-- Simultaneous volume-preserving changes of basis and translations of every column,
including the center. This gives a lower bound for any measurable thickened section. -/
theorem affine_sample_thickness {I J : Type*} [Fintype I] [Fintype J]
    (W : (I → ℝ) ≃ₗ[ℝ] (I → ℝ)) (hW : |LinearMap.det W.symm.toLinearMap| = 1)
    (base : J → I → ℝ) (S T : Set (J → I → ℝ)) (hT : MeasurableSet T)
    (hin : ∀ u ∈ S, (fun j ↦ base j + W (u j)) ∈ T) : volume S ≤ volume T := by
  have hm : MeasurePreserving W := by
    refine ⟨W.toContinuousLinearEquiv.continuous.measurable, ?_⟩
    ext A hA
    have hWm : Measurable (W : (I → ℝ) → (I → ℝ)) := W.toContinuousLinearEquiv.continuous.measurable
    rw [Measure.map_apply hWm hA,
      Measure.addHaar_preimage_linearEquiv, hW]
    simp
  have hcols : MeasurePreserving (fun (u : J → I → ℝ) j ↦ base j + W (u j)) :=
    volume_preserving_pi (fun j ↦ (measurePreserving_add_left volume (base j)).comp hm)
  exact (measure_mono hin).trans_eq (hcols.measure_preimage hT.nullMeasurableSet)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
