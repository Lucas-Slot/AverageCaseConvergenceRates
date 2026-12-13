import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalFlagFifthWidths

/-! The original flag coordinates left after measuring the soft slopes, the
pure Taylor rows and the vertical mixed cubic and fourth. Their independent
widths account for the rest of the physical flag volume. -/

noncomputable section

open Set Finset MeasureTheory
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

abbrev MixedComplementSoftSlot := {p : SoftSlot // 0 < (p.val 2).val ∧ ((p.val 2).val=1 → (p.val 1).val < 2)}
abbrev MixedComplementFlagSlot (h : ℕ) := MixedComplementSoftSlot ⊕ Fin h × Option (Fin 3)

def complementFlagSlot (h : ℕ) : MixedComplementFlagSlot h ↪ DerivativeSlot h :=
  (Function.Embedding.subtype _).sumMap (Function.Embedding.refl _)

def fullDerivativeSlot {h d : ℕ} (hd : 3 ≤ 2*d) : DerivativeSlot h ↪ PoleJetIndex (3+h) (2*d) (2*d) where
  toFun s := ⟨(derivativeSlotEmbedding hd s).val,(derivativeSlotEmbedding hd s).property.trans hd⟩
  inj' s t he := (derivativeSlotEmbedding hd).injective (Subtype.ext (congrArg (fun w : PoleJetIndex (3+h) (2*d) (2*d) ↦ w.val) he))

theorem fullDerivativeSlot_exponent {h d : ℕ} (hd : 3 ≤ 2*d) (s : DerivativeSlot h) (i : Fin (3+h)) :
    tangentExponent (fullDerivativeSlot hd s).val i=slotExponent s i := by
  change ((poleTaylorIndex (slotExponent s) ((slotExponent_order s).trans hd)).val i.castSucc).val=_
  rw [poleTaylorIndex_castSucc]

private theorem cast_axis_ne_outer {h : ℕ} (i : Fin 3) (k : Fin h) : Fin.castAdd h i ≠ Fin.natAdd 3 k := by
  intro hi
  have hh := congrArg Fin.val hi
  simp only [Fin.val_castAdd,Fin.val_natAdd] at hh
  omega

private theorem retained_nonsoft {h : ℕ} (s : MixedComplementFlagSlot h) :
    ∃ k ∉ range (softFlagEmbedding h), slotExponent (complementFlagSlot h s) k ≠ 0 := by
  cases s with
  | inl p =>
    let j := middleHardIndex h
    refine ⟨packedHardAxis h j,packedHardAxis_outside j,?_⟩
    rw [show j=middleHardIndex h from rfl,middleHardAxis]
    change Fin.addCases (fun k ↦ (p.val.val k).val) (fun _ ↦ 0) (Fin.castAdd h 2) ≠ 0
    simpa using p.property.1.ne'
  | inr s =>
    obtain ⟨k,o⟩ := s
    refine ⟨Fin.natAdd 3 k,?_,?_⟩
    · rintro ⟨i,hi⟩
      rw [softFlagEmbedding_cast] at hi
      exact cast_axis_ne_outer _ _ hi
    · change slotExponent (.inr (k,o)) (Fin.natAdd 3 k) ≠ 0
      simp [slotExponent]

private theorem retained_not_mixed {h : ℕ} (s : MixedComplementFlagSlot h) (k : Fin 2) :
    ¬ ∀ z, mixedPhysicalExponent (softFlagEmbedding h 1) (packedHardAxis h (middleHardIndex h)) (2+k.val) z=
      slotExponent (complementFlagSlot h s) z := by
  intro he
  cases s with
  | inl p =>
    have h₁ := he (Fin.castAdd h 1)
    have h₂ := he (Fin.castAdd h 2)
    change _=slotExponent (.inl p.val) _ at h₁ h₂
    simp [mixedPhysicalExponent,slotExponent,softFlagEmbedding_cast,middleHardAxis,Finsupp.single_apply] at h₁ h₂
    have hh := p.property.2 h₂.symm
    omega
  | inr s =>
    obtain ⟨l,o⟩ := s
    have hh := he (Fin.natAdd 3 l)
    change _=slotExponent (.inr (l,o)) _ at hh
    simp [mixedPhysicalExponent,slotExponent,softFlagEmbedding_cast,middleHardAxis,Finsupp.single_apply,cast_axis_ne_outer] at hh

def retainedFlagEmbedding {h d : ℕ} (hd : 4 ≤ 2*d) : MixedComplementFlagSlot h ↪
    mixedPairComplement hd (softFlagEmbedding h) 1 (packedHardAxis h (middleHardIndex h)) (packedHardAxis_outside _) where
  toFun s := by
    let e := softFlagEmbedding h
    let x := fullDerivativeSlot (by omega : 3 ≤ 2*d) (complementFlagSlot h s)
    let k := (retained_nonsoft s).choose
    have hk := (retained_nonsoft s).choose_spec.1
    have hv := (retained_nonsoft s).choose_spec.2
    have hn (i : Fin 2) : e i ≠ k := fun he ↦ hk ⟨i,he⟩
    have hE (i) : tangentExponent x.val i=slotExponent (complementFlagSlot h s) i := fullDerivativeSlot_exponent .. 
    have h₁ : x ∉ range (e.trans (gradientSlot (by omega : 1 ≤ 2*d))) := by
      rintro ⟨i,hi⟩
      change gradientSlot (by omega) (e i)=x at hi
      have hh := hE k
      rw [←hi,gradientSlot_exponent,Finsupp.single_eq_of_ne (hn i).symm] at hh
      exact hv hh.symm
    let y : slopeComplement (by omega : 1 ≤ 2*d) e := ⟨x,h₁⟩
    have h₂ : y ∉ range (binaryInSlopeComplement hd e) := by
      rintro ⟨i,hi⟩
      have h := congrArg Subtype.val hi
      change binaryPhysicalSlot hd e i=x at h
      have hh := hE k
      rw [←h,binaryPhysicalSlot_exponent] at hh
      simp [binaryPhysicalExponent,Finsupp.single_apply,hn] at hh
      exact hv hh.symm
    let z : slopeJetRemainder hd e := ⟨y,h₂⟩
    refine ⟨z,?_⟩
    rintro ⟨i,hi⟩
    exact retained_not_mixed s i (fun v ↦ by
      have h := congrArg (fun w : slopeJetRemainder hd e ↦ tangentExponent w.val.val.val v) hi
      change tangentExponent (mixedRemainderSlot hd e 1 _ (packedHardAxis_outside (middleHardIndex _)) i).val.val.val v=tangentExponent x.val v at h
      rw [mixedRemainderSlot_exponent] at h
      exact h.trans (hE v))
  inj' s t he := (complementFlagSlot h).injective ((fullDerivativeSlot (by omega : 3 ≤ 2*d)).injective
    (congrArg (fun w ↦ w.val.val.val) he))

private theorem retained_soft_count (i : Fin 10) :
    (univ.filter fun p : MixedComplementSoftSlot ↦ softKind p.val=i).card=(![0,1,0,0,2,0,1,0,0,5] : Fin 10 → ℕ) i := by
  fin_cases i <;> decide

theorem retained_flag_width_product (h : ℕ) (r a : ℝ) :
    (∏ s : MixedComplementFlagSlot h, jetWidth r a (slotKind (complementFlagSlot h s))) = r^(4+4*h)*a^(10+h) := by
  let v := jetWidth r a
  have H := Finset.prod_fiberwise' (univ : Finset MixedComplementSoftSlot) (fun p ↦ softKind p.val) v
  simp only [prod_const,retained_soft_count] at H
  rw [Fintype.prod_sum_type]
  change (∏ p : MixedComplementSoftSlot, v (softKind p.val))*(∏ j : Fin h × Option (Fin 3), v (hardKind j.2))=_
  rw [←H,Fintype.prod_prod_type]
  simp [v,Fin.prod_univ_succ,Fintype.prod_option,hardKind,jetWidth,pow_add,pow_mul,mul_pow]
  ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
