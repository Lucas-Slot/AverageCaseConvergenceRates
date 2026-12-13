import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ProjectedStoppedJetVolume
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalSlopeJetBlocks
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RawStoppedJetVolume

/-! The projected stationary-jet estimate in the original nonlinear Gaussian
coordinates. The two soft slopes may depend on all twelve coordinates. -/

noncomputable section
open Set Metric Complex Matrix MeasureTheory
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def slopeNonlinearBlocks {h d : ℕ} (hd : 4 ≤ 2*d) (p : Fin (3+h) → ℝ)
    (U : ChartFrame (3+h)) (G : Form ((3+h)+1) (2*d)) :=
  splitAfterSlopes hd (softFlagEmbedding h) (slopeFiberCoordinates (by omega) p U G)

def remainderInBinaryComplement {n d : ℕ} (hd : 4 ≤ 2*d) (e : Fin 2 ↪ Fin n)
    (j : slopeJetRemainder hd e) : binaryComplement hd e :=
  ⟨j.val.val,fun ⟨i,hi⟩ ↦ j.property ⟨i,Subtype.ext hi⟩⟩

theorem slopeNonlinearBlocks_read {h d : ℕ} (hd : 4 ≤ 2*d) (p : Fin (3+h) → ℝ)
    (U : ChartFrame (3+h)) (F : Form ((3+h)+1) (2*d)) :
    slopeNonlinearBlocks hd p U F =
      ((binaryFiberJet hd p U F).1,(binaryFiberJet hd p U F).2 ∘ remainderInBinaryComplement hd (softFlagEmbedding h)) := by
  unfold slopeNonlinearBlocks slopeFiberCoordinates
  rw [←fullTaylorCoordinates_apply]
  rfl

theorem slopeNonlinearBlocks_family {h d : ℕ} (hd : 4 ≤ 2*d) (p : Fin (3+h) → ℝ)
    (U : ChartFrame (3+h)) (T : ChartFrame 2) (m g : ℝ) (F : Form ((3+h)+1) (2*d)) (u : Fin 12 → ℝ) :
    let Z := slopeNonlinearBlocks hd p U F
    slopeNonlinearBlocks hd p U (physicalCoefficientForm hd p U T m g F u) =
      (Z.1+(physicalBlockMatrix T m g).mulVec u,Z.2) := by
  let B := binaryFiberJet hd p U F
  have he : binaryFiberForm hd p U B.1 B.2 = F := by
    simp [B,binaryFiberForm,binaryFiberJet]
  have H := physicalCoefficientForm_fiber hd p U T m g u B.1 B.2
  rw [he] at H
  simp only [H,slopeNonlinearBlocks_read,binaryFiberJet_form,B]

theorem projected_raw_jet_volume (h d : ℕ) (hd : 4 ≤ 2*d) {c δ R t J M L P₀ : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (ht : 0 < t) (hJ : 0 ≤ J) (hM : 0 ≤ M) (hP : 0 ≤ P₀) :
    ∃ η : ℝ, 0 < η ∧ ∀ {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)}, ‖frameParameters p U‖ ≤ L →
      ∀ {a : ℝ} (ha : 0 < a), a ≤ 1 → ∀ {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
        {B H Q V : ℝ} (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V), P.r/a ≤ η →
        ∀ (T : ChartFrame 2) {m : ℝ}, m ≠ 0 → (∀ z ∈ ball 0 (P₀+5), ‖complexFrame T z‖ ≤ η) →
        ∀ (x : Fin 2 → ℝ), ‖x‖ ≤ P₀ → ∀ E W : Set (Fin 12 → ℝ),
        (∀ u ∈ E, ∃ (G : Form ((3+h)+1) (2*d)) (P' : StoppingInput (3+h)) (b : ℝ) (hb : 0 < b),
          slopeNonlinearBlocks hd p U G = (u,(slopeNonlinearBlocks hd p U F).2) ∧
          a ≤ 2*b ∧ b ≤ 2*a ∧ P'.r/b ≤ η ∧
          ∃ S' : SampledPlanarResidual G p U P' b δ hb hδ c B R t H J M Q V,
            (fun i ↦ (binaryComplexRow i (S'.targetSection a T m) (realSlice x)).re) ∈ W) →
          volume E ≤ ENNReal.ofReal |(physicalBlockMatrix T m (δ*a)).det| *(2*volume W) := by
  obtain ⟨η,hη,H⟩ := projected_stopped_jet_volume (c := c) (L := L) h d hd hδ hR ht hJ hM hP
  refine ⟨η,hη,?_⟩
  intro p U hp a ha ha₁ F P B H₀ Q V S hσ T m hm hT x hx E W hwin
  let A := physicalBlockMatrix T m (δ*a)
  let q := (slopeNonlinearBlocks hd p U F).1
  let E' := (fun u ↦ q+A.mulVec u) ⁻¹' E
  have hsub : F-F ∈ hardPlaneKernel p U := by simp
  have hvol := H hp ha ha₁ S hσ T hm hT F hsub x hx E' W (by
    intro u hu
    obtain ⟨G,P',b,hb,hG,hs,S'⟩ := hwin _ hu
    refine ⟨G,P',b,hb,?_,hs,S'⟩
    apply (splitAfterSlopes hd (softFlagEmbedding h)).injective
    change slopeNonlinearBlocks hd p U (physicalCoefficientForm hd p U T m (δ*a) F u) = slopeNonlinearBlocks hd p U G
    rw [slopeNonlinearBlocks_family,hG])
  rw [affine_matrix_volume A (physicalBlockMatrix_det_ne_zero T hm (mul_ne_zero hδ.ne' ha.ne')) q E]
  exact mul_le_mul_of_nonneg_left hvol bot_le

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
