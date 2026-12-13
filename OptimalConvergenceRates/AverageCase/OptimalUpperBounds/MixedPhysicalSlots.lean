import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalSlopeJetBlocks

/-! The mixed cubic and fourth used by the fifth test are two distinct
coordinates of the remaining Gaussian block after the soft slopes and
all twelve pure nonlinear coordinates have been removed. -/

noncomputable section

open Set Finset MvPolynomial MeasureTheory
open scoped Classical
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def mixedPhysicalExponent {n : ℕ} (a b : Fin n) (k : ℕ) : Fin n →₀ ℕ :=
  Finsupp.single a k+Finsupp.single b 1

theorem mixedPhysicalExponent_degree {n : ℕ} (a b : Fin n) (k : ℕ) :
    (mixedPhysicalExponent a b k).degree=k+1 := by simp [mixedPhysicalExponent,map_add]

def mixedPhysicalSlot {n d : ℕ} (a b : Fin n) (k : ℕ) (hk : k+1 ≤ 2*d) : PoleJetIndex n (2*d) (2*d) :=
  let z := mixedPhysicalExponent a b k
  have H : ∑ i, z i ≤ 2*d := by rw [←Finsupp.degree_eq_sum,mixedPhysicalExponent_degree]; exact hk
  ⟨poleTaylorIndex (fun i ↦ z i) H, by simpa using H⟩

theorem mixedPhysicalSlot_exponent {n d : ℕ} (a b : Fin n) {k : ℕ} (hk : k+1 ≤ 2*d) :
    tangentExponent (mixedPhysicalSlot a b k hk).val=mixedPhysicalExponent a b k := by
  ext j
  simp [mixedPhysicalSlot]

def mixedRemainderSlot {n d : ℕ} (hd : 4 ≤ 2*d) (e : Fin 2 ↪ Fin n) (i : Fin 2)
    (b : Fin n) (hb : b ∉ Set.range e) (j : Fin 2) : slopeJetRemainder hd e := by
  let k := 2+j.val
  have hk : k+1 ≤ 2*d := by dsimp [k]; omega
  let y := mixedPhysicalSlot (e i) b k hk
  have hbe (a : Fin 2) : b ≠ e a := fun h ↦ hb ⟨a,h.symm⟩
  have hval : tangentExponent y.val b=1 := by
    rw [mixedPhysicalSlot_exponent]
    simp [mixedPhysicalExponent,Finsupp.single_apply,hbe i,Ne.symm (hbe i)]
  have hs : y ∉ Set.range (e.trans (gradientSlot (by omega : 1 ≤ 2*d))) := by
    rintro ⟨a,ha⟩
    change gradientSlot (by omega : 1 ≤ 2*d) (e a)=y at ha
    rw [←ha,gradientSlot_exponent] at hval
    simp [Finsupp.single_apply,hbe a,Ne.symm (hbe a)] at hval
  refine ⟨⟨y,hs⟩,?_⟩
  rintro ⟨a,ha⟩
  have he := congrArg Subtype.val ha
  change binaryPhysicalSlot hd e a=y at he
  rw [←he,binaryPhysicalSlot_exponent] at hval
  simp [binaryPhysicalExponent,Finsupp.single_apply,hbe,fun a ↦ Ne.symm (hbe a)] at hval

theorem mixedRemainderSlot_exponent {n d : ℕ} (hd : 4 ≤ 2*d) (e : Fin 2 ↪ Fin n) (i : Fin 2)
    (b : Fin n) (hb : b ∉ Set.range e) (j : Fin 2) :
    tangentExponent (mixedRemainderSlot hd e i b hb j).val.val.val=mixedPhysicalExponent (e i) b (2+j.val) :=
  mixedPhysicalSlot_exponent (e i) b (show (2+j.val)+1 ≤ 2*d by omega)

def mixedPairEmbedding {n d : ℕ} (hd : 4 ≤ 2*d) (e : Fin 2 ↪ Fin n) (i : Fin 2)
    (b : Fin n) (hb : b ∉ Set.range e) : Fin 2 ↪ slopeJetRemainder hd e where
  toFun := mixedRemainderSlot hd e i b hb
  inj' := by
    intro u v huv
    have H := congrArg (fun z : slopeJetRemainder hd e ↦ (tangentExponent z.val.val.val).degree) huv
    simp only [mixedRemainderSlot_exponent,mixedPhysicalExponent_degree] at H
    exact Fin.ext (by omega)

def mixedPairComplement {n d : ℕ} (hd : 4 ≤ 2*d) (e : Fin 2 ↪ Fin n) (i : Fin 2)
    (b : Fin n) (hb : b ∉ Set.range e) :=
  {z : slopeJetRemainder hd e // z ∉ Set.range (mixedPairEmbedding hd e i b hb)}

noncomputable instance {n d : ℕ} (hd : 4 ≤ 2*d) (e : Fin 2 ↪ Fin n) (i : Fin 2)
    (b : Fin n) (hb : b ∉ Set.range e) : Fintype (mixedPairComplement hd e i b hb) := by
  unfold mixedPairComplement
  infer_instance

def mixedPairIndexEquiv {n d : ℕ} (hd : 4 ≤ 2*d) (e : Fin 2 ↪ Fin n) (i : Fin 2)
    (b : Fin n) (hb : b ∉ Set.range e) :
    Fin 2 ⊕ mixedPairComplement hd e i b hb ≃ slopeJetRemainder hd e :=
  let j := mixedPairEmbedding hd e i b hb
  (Equiv.sumCongr (Equiv.ofInjective j j.injective) (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ Set.range j))

def splitMixedPair {n d : ℕ} (hd : 4 ≤ 2*d) (e : Fin 2 ↪ Fin n) (i : Fin 2)
    (b : Fin n) (hb : b ∉ Set.range e) :
    (slopeJetRemainder hd e → ℝ) ≃ᵐ (Fin 2 → ℝ) × (mixedPairComplement hd e i b hb → ℝ) :=
  ((MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (mixedPairIndexEquiv hd e i b hb)).symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ))

theorem splitMixedPair_preserving {n d : ℕ} (hd : 4 ≤ 2*d) (e : Fin 2 ↪ Fin n) (i : Fin 2)
    (b : Fin n) (hb : b ∉ Set.range e) : MeasurePreserving (splitMixedPair hd e i b hb) volume volume :=
  (volume_measurePreserving_sumPiEquivProdPi (fun _ ↦ ℝ)).comp
    (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) (mixedPairIndexEquiv hd e i b hb)).symm

theorem splitMixedPair_values {n d : ℕ} (hd : 4 ≤ 2*d) (e : Fin 2 ↪ Fin n) (i : Fin 2)
    (b : Fin n) (hb : b ∉ Set.range e) (z : slopeJetRemainder hd e → ℝ) :
    splitMixedPair hd e i b hb z=(fun j ↦ z (mixedRemainderSlot hd e i b hb j),fun k ↦ z k.val) := rfl

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
