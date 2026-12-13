import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TrueStoppedJetVolume
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalBlockCoordinates

/-! The fixed-center box estimate on a slice of the original projective
Gaussian coordinates. Its determinant is computed in the raw Taylor units. -/

noncomputable section
open Set Metric Complex Matrix MeasureTheory
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem affine_matrix_volume {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.det ≠ 0)
    (q : Fin n → ℝ) (E : Set (Fin n → ℝ)) :
    volume E = ENNReal.ofReal |A.det| * volume ((fun u ↦ q+A.mulVec u) ⁻¹' E) := by
  let L := A.toLin'
  let B := (fun z ↦ q+z) ⁻¹' E
  have hd : L.det = A.det := LinearMap.det_toLin' A
  have hs : Function.Surjective L := (L.equivOfDetNeZero (hd ▸ hA)).surjective
  calc volume E = volume B := (measure_preimage_add volume q E).symm
       _ = volume (L '' (L ⁻¹' B)) := congrArg volume (image_preimage_eq B hs).symm
       _ = _ := by rw [Measure.addHaar_image_linearMap,hd]; rfl

theorem raw_stopped_jet_volume (h d : ℕ) (hd : 4 ≤ 2*d) {c δ R t J M L P₀ : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (ht : 0 < t) (hJ : 0 ≤ J) (hM : 0 ≤ M) (hP : 0 ≤ P₀) :
    ∃ η : ℝ, 0 < η ∧ ∀ {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)}, ‖frameParameters p U‖ ≤ L →
      ∀ (y : binaryComplement hd (softFlagEmbedding h) → ℝ) (q : Fin 12 → ℝ)
        {a : ℝ} (ha : 0 < a), a ≤ 1 → ∀ {P : StoppingInput (3+h)} {B H Q V : ℝ},
        let form (v : Fin 12 → ℝ) := binaryFiberForm hd p U v y
        ∀ (S : SampledPlanarResidual (form q) p U P a δ ha hδ c B R t H J M Q V), P.r/a ≤ η →
        ∀ (T : ChartFrame 2) {m : ℝ}, m ≠ 0 → (∀ z ∈ ball 0 (P₀+5), ‖complexFrame T z‖ ≤ η) →
        ∀ (x : Fin 2 → ℝ), ‖x‖ ≤ P₀ → ∀ (E : Set (Fin 12 → ℝ)) (W : Set (Fin 12 → ℝ)),
        (∀ u ∈ E, ∃ (P' : StoppingInput (3+h)) (b : ℝ) (hb : 0 < b),
          a ≤ 2*b ∧ b ≤ 2*a ∧ P'.r/b ≤ η ∧
          ∃ S' : SampledPlanarResidual (form u) p U P' b δ hb hδ c B R t H J M Q V,
            (fun i ↦ (binaryComplexRow i (S'.targetSection a T m) (realSlice x)).re) ∈ W) →
          volume E ≤ ENNReal.ofReal |(physicalBlockMatrix T m (δ*a)).det| * (2*volume W) := by
  obtain ⟨η,hη,H⟩ := true_stopped_jet_volume (c := c) (L := L) h d hd hδ hR ht hJ hM hP
  refine ⟨η,hη,?_⟩
  intro p U hp y q a ha ha₁ P B H₀ Q V form S hσ T m hm hT x hx E W hbox
  let A := physicalBlockMatrix T m (δ*a)
  let E' := (fun u ↦ q+A.mulVec u) ⁻¹' E
  have hsub : form q-form q ∈ hardPlaneKernel p U := by simp
  have hvol := H hp ha ha₁ S hσ T hm hT (form q) hsub x hx E' W (by
    intro u hu
    have eq := physicalCoefficientForm_fiber hd p U T m (δ*a) u q y
    change physicalCoefficientForm hd p U T m (δ*a) (form q) u = form (q+A.mulVec u) at eq
    rw [eq]
    exact hbox _ hu)
  rw [affine_matrix_volume A (physicalBlockMatrix_det_ne_zero T hm (mul_ne_zero hδ.ne' ha.ne')) q E]
  exact mul_le_mul_of_nonneg_left hvol (bot_le : 0 ≤ ENNReal.ofReal |A.det|)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
