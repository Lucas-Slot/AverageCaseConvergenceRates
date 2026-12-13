import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.BinaryPhysicalCoordinates

/-! Splitting the original Gaussian coordinates into two soft slopes, the
twelve pure binary coefficients, and all remaining Taylor coefficients. -/

noncomputable section
open Set MeasureTheory Finset
open scoped ENNReal Classical
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem gradientSlot_exponent {n d : ℕ} (hd : 1 ≤ 2*d) (j : Fin n) :
    tangentExponent (gradientSlot hd j).val = Finsupp.single j 1 := by
  change tangentExponent (partialJetIndex le_rfl [j] (by simpa using hd)).val = _
  simp [partialExponent]

def binaryInSlopeComplement {n d : ℕ} (hd : 4 ≤ 2*d) (e : Fin 2 ↪ Fin n) :
    Fin 12 ↪ slopeComplement ((by decide : 1 ≤ 4).trans hd) e where
  toFun i := ⟨binaryPhysicalSlot hd e i,by
    rintro ⟨j,hj⟩
    change gradientSlot ((by decide : 1 ≤ 4).trans hd) (e j) = binaryPhysicalSlot hd e i at hj
    have H := congrArg (fun z : PoleJetIndex n (2*d) (2*d) ↦ ∑ k, tangentExponent z.val k) hj
    rw [gradientSlot_exponent,binaryPhysicalSlot_exponent,binaryPhysicalExponent_sum] at H
    have hh := (binaryJetDegree_le i).1
    simp at H
    omega⟩
  inj' := fun _ _ he ↦ (binaryPhysicalSlot hd e).injective (congrArg Subtype.val he)

def slopeJetRemainder {n d : ℕ} (hd : 4 ≤ 2*d) (e : Fin 2 ↪ Fin n) :=
  {u : slopeComplement ((by decide : 1 ≤ 4).trans hd) e // u ∉ range (binaryInSlopeComplement hd e)}

noncomputable instance {n d : ℕ} (hd : 4 ≤ 2*d) (e : Fin 2 ↪ Fin n) :
    Fintype (slopeJetRemainder hd e) := by unfold slopeJetRemainder; infer_instance

def remainingIndexEquiv {n d : ℕ} (hd : 4 ≤ 2*d) (e : Fin 2 ↪ Fin n) :
    Fin 12 ⊕ slopeJetRemainder hd e ≃ slopeComplement ((by decide : 1 ≤ 4).trans hd) e :=
  let j := binaryInSlopeComplement hd e
  (Equiv.sumCongr (Equiv.ofInjective j j.injective) (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ range j))

def splitAfterSlopes {n d : ℕ} (hd : 4 ≤ 2*d) (e : Fin 2 ↪ Fin n) :
    (slopeComplement ((by decide : 1 ≤ 4).trans hd) e → ℝ) ≃ᵐ (Fin 12 → ℝ) × (slopeJetRemainder hd e → ℝ) :=
  ((MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (remainingIndexEquiv hd e)).symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ))

theorem splitAfterSlopes_preserving {n d : ℕ} (hd : 4 ≤ 2*d) (e : Fin 2 ↪ Fin n) :
    MeasurePreserving (splitAfterSlopes hd e) volume volume :=
  (volume_measurePreserving_sumPiEquivProdPi (fun _ ↦ ℝ)).comp
    (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) (remainingIndexEquiv hd e)).symm

def splitSlopeJetBlocks {n d : ℕ} (hd : 4 ≤ 2*d) (e : Fin 2 ↪ Fin n) :
    (PoleJetIndex n (2*d) (2*d) → ℝ) ≃ᵐ TiltPlane × (Fin 12 → ℝ) × (slopeJetRemainder hd e → ℝ) :=
  (splitTiltJet (slopeIndexEquiv ((by decide : 1 ≤ 4).trans hd) e)).trans
    ((MeasurableEquiv.refl _).prodCongr (splitAfterSlopes hd e))

theorem splitSlopeJetBlocks_preserving {n d : ℕ} (hd : 4 ≤ 2*d) (e : Fin 2 ↪ Fin n) :
    MeasurePreserving (splitSlopeJetBlocks hd e) volume volume :=
  ((MeasurePreserving.id volume).prod (splitAfterSlopes_preserving hd e)).comp
    (splitTiltJet_preserving (slopeIndexEquiv _ e))

theorem splitSlopeJetBlocks_values {n d : ℕ} (hd : 4 ≤ 2*d) (e : Fin 2 ↪ Fin n)
    (u : PoleJetIndex n (2*d) (2*d) → ℝ) :
    splitSlopeJetBlocks hd e u = (WithLp.toLp 2 (fun j ↦ u (gradientSlot (by omega) (e j))),
      fun i ↦ u (binaryPhysicalSlot hd e i),fun j ↦ u j.val.val) := rfl

theorem slope_jet_volume {n d : ℕ} (hd : 4 ≤ 2*d) (e : Fin 2 ↪ Fin n)
    (E : Set (TiltPlane × (Fin 12 → ℝ) × (slopeJetRemainder hd e → ℝ))) (hE : MeasurableSet E) :
    volume (splitSlopeJetBlocks hd e ⁻¹' E) = ∫⁻ y : slopeJetRemainder hd e → ℝ,
      ∫⁻ u : Fin 12 → ℝ, volume ((fun v : TiltPlane ↦ (v,u,y)) ⁻¹' E) := by
  rw [(splitSlopeJetBlocks_preserving hd e).measure_preimage hE.nullMeasurableSet]
  change (volume.prod (volume.prod volume)) E = _
  rw [Measure.prod_apply_symm hE,lintegral_prod_symm]
  exact (measurable_measure_prodMk_right hE).aemeasurable

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
