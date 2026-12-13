import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalSlopeSlices
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.NormalizedPhysicalSlots

/-! Splitting the original full projective Taylor coordinates into the twelve
pure binary coefficients of degrees two through four and their complement. -/

noncomputable section
open Set Finset MvPolynomial MeasureTheory
open scoped Classical
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem binaryJetPowers_injective : Function.Injective binaryJetPowers := by
  intro i j h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.ext
  unfold binaryJetPowers at h₁ h₂
  split_ifs at h₁ <;> simp_all <;> omega

def binaryPhysicalExponent {n : ℕ} (e : Fin 2 ↪ Fin n) (i : Fin 12) : Fin n →₀ ℕ :=
  Finsupp.single (e 0) (binaryJetPowers i).1 + Finsupp.single (e 1) (binaryJetPowers i).2

theorem binaryPhysicalExponent_sum {n : ℕ} (e : Fin 2 ↪ Fin n) (i : Fin 12) :
    ∑ j, binaryPhysicalExponent e i j = binaryJetDegree i := by
  rw [←Finsupp.degree_eq_sum]
  simp [binaryPhysicalExponent,binaryJetDegree,map_add]

def binaryPhysicalSlot {n d : ℕ} (hd : 4 ≤ 2*d) (e : Fin 2 ↪ Fin n) : Fin 12 ↪ PoleJetIndex n (2*d) (2*d) where
  toFun i :=
    let v := binaryPhysicalExponent e i
    have H : ∑ j, v j ≤ 2*d := (binaryPhysicalExponent_sum e i).le.trans ((binaryJetDegree_le i).2.trans hd)
    ⟨poleTaylorIndex (fun j ↦ v j) H, by simpa using H⟩
  inj' := by
    intro i j he
    have H (k) := congrArg (fun u : PoleJetIndex n (2*d) (2*d) ↦ tangentExponent u.val (e k)) he
    apply binaryJetPowers_injective
    have hne : e 0 ≠ e 1 := fun hh ↦ (by decide : (0 : Fin 2) ≠ 1) (e.injective hh)
    exact Prod.ext (by simpa [binaryPhysicalExponent,Finsupp.single_apply,hne,Ne.symm hne] using H 0)
      (by simpa [binaryPhysicalExponent,Finsupp.single_apply,hne,Ne.symm hne] using H 1)

theorem binaryPhysicalSlot_exponent {n d : ℕ} (hd : 4 ≤ 2*d) (e : Fin 2 ↪ Fin n) (i : Fin 12) :
    tangentExponent (binaryPhysicalSlot hd e i).val = binaryPhysicalExponent e i := by
  ext j
  have H := (binaryPhysicalExponent_sum e i).le.trans ((binaryJetDegree_le i).2.trans hd)
  change ((poleTaylorIndex (fun k ↦ binaryPhysicalExponent e i k) H).val j.castSucc).val = _
  simp

def rawBinaryPolynomial (i : Fin 12) : MvPolynomial (Fin 2) ℝ :=
  X 0^(binaryJetPowers i).1 * X 1^(binaryJetPowers i).2

theorem rawBinaryPolynomial_homogeneous (i : Fin 12) : (rawBinaryPolynomial i).IsHomogeneous (binaryJetDegree i) := by
  simpa only [rawBinaryPolynomial,binaryJetDegree,one_mul] using
    ((isHomogeneous_X (R := ℝ) (0 : Fin 2)).pow (binaryJetPowers i).1).mul
      ((isHomogeneous_X (R := ℝ) (1 : Fin 2)).pow (binaryJetPowers i).2)

def rawPhysicalSlot {h d : ℕ} (hd : 4 ≤ 2*d) (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h)) (i : Fin 12) :=
  (fullProjectiveJet p U).symm (pureSoftJet ((binaryJetDegree_le i).2.trans hd)
    (rawBinaryPolynomial i) (rawBinaryPolynomial_homogeneous i))

theorem fullTaylorCoordinates_rawPhysicalSlot {h d : ℕ} (hd : 4 ≤ 2*d) (p : Fin (3+h) → ℝ)
    (U : ChartFrame (3+h)) (i : Fin 12) :
    fullTaylorCoordinates p U (rawPhysicalSlot hd p U i) = Pi.single (binaryPhysicalSlot hd (softFlagEmbedding h) i) 1 := by
  funext j
  change ((jetCoordinatesEquiv le_rfl).symm (fullProjectiveJet p U ((fullProjectiveJet p U).symm _))) j = _
  rw [LinearEquiv.apply_symm_apply]
  let e := softFlagEmbedding h
  change (rename e (rawBinaryPolynomial i)).coeff (tangentExponent j.val) =
    (Pi.single (binaryPhysicalSlot hd e i) (1:ℝ) : PoleJetIndex (3+h) (2*d) (2*d) → ℝ) j
  simp only [rawBinaryPolynomial,map_mul,map_pow,rename_X]
  simp only [X_pow_eq_monomial,monomial_mul_monomial,one_mul,coeff_monomial]
  have he : binaryPhysicalExponent e i = tangentExponent j.val ↔ binaryPhysicalSlot hd e i = j := by
    rw [←binaryPhysicalSlot_exponent hd]
    exact ⟨fun h ↦ Subtype.ext (tangentExponent_injective _ _ h),fun h ↦ h ▸ rfl⟩
  change (if binaryPhysicalExponent e i = tangentExponent j.val then 1 else 0) = _
  rw [if_congr he rfl rfl]
  simp [Pi.single_apply,eq_comm]

def binaryComplement {n d : ℕ} (hd : 4 ≤ 2*d) (e : Fin 2 ↪ Fin n) :=
  {u : PoleJetIndex n (2*d) (2*d) // u ∉ range (binaryPhysicalSlot hd e)}

noncomputable instance {n d : ℕ} (hd : 4 ≤ 2*d) (e : Fin 2 ↪ Fin n) :
    Fintype (binaryComplement hd e) := by unfold binaryComplement; infer_instance

def binaryIndexEquiv {n d : ℕ} (hd : 4 ≤ 2*d) (e : Fin 2 ↪ Fin n) :
    Fin 12 ⊕ binaryComplement hd e ≃ PoleJetIndex n (2*d) (2*d) :=
  let j := binaryPhysicalSlot hd e
  (Equiv.sumCongr (Equiv.ofInjective j j.injective) (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ range j))

def splitBinaryJet {n d : ℕ} (hd : 4 ≤ 2*d) (e : Fin 2 ↪ Fin n) :
    (PoleJetIndex n (2*d) (2*d) → ℝ) ≃ᵐ (Fin 12 → ℝ) × (binaryComplement hd e → ℝ) :=
  ((MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (binaryIndexEquiv hd e)).symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ))

theorem splitBinaryJet_preserving {n d : ℕ} (hd : 4 ≤ 2*d) (e : Fin 2 ↪ Fin n) :
    MeasurePreserving (splitBinaryJet hd e) volume volume :=
  (volume_measurePreserving_sumPiEquivProdPi (fun _ ↦ ℝ)).comp
    (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) (binaryIndexEquiv hd e)).symm

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
