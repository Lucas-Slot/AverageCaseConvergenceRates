import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PackedMixedSlice
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FlagSlotWeights

/-! Reading the enlarged third-order flag box in the full Taylor polynomial
used by the physical fifth. The middle axis is fixed before sampling. -/

noncomputable section

open Finset
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem full_flag_slot_coefficient {h d : ℕ} (hd : 3 ≤ 2*d) (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h))
    (F : Form ((3+h)+1) (2*d)) (s : DerivativeSlot h) (e : Fin (3+h) →₀ ℕ) (he : ∀ j, e j=slotExponent s j) :
    (fullProjectiveJet p U F).val.coeff e=projectiveTaylorBlock hd p U F (derivativeSlotEmbedding hd s) := by
  let l := (slotDirections s).reverse
  have hl : l.length ≤ 3 := by simpa [l] using slotDirections_length s
  have hidx : partialJetIndex hd l hl=derivativeSlotEmbedding hd s := by
    apply Subtype.ext
    apply tangentExponent_injective
    ext j
    rw [partialJetIndex_exponent]
    change partialExponent (slotDirections s).reverse j=((poleTaylorIndex (slotExponent s) ((slotExponent_order s).trans hd)).val j.castSucc).val
    rw [poleTaylorIndex_castSucc,slotDirections_exponent]
  have h₁ := projectiveTaylorBlock_mixedPartial le_rfl F p U l (hl.trans hd)
  have h₂ := projectiveTaylorBlock_mixedPartial hd F p U l hl
  rw [hidx] at h₂
  rw [←fullProjectiveJet_coordinates] at h₁
  have hE : partialExponent l=e := Finsupp.ext (fun j ↦ (slotDirections_exponent s j).trans (he j).symm)
  change _=(partialMultiplicity l 0:ℝ)*(fullProjectiveJet p U F).val.coeff (tangentExponent (partialJetIndex le_rfl l (hl.trans hd)).val) at h₁
  rw [partialJetIndex_exponent,hE] at h₁
  exact mul_left_cancel₀ (by exact_mod_cast (partialMultiplicity_pos l 0).ne') (h₁.symm.trans h₂)

def middleHardIndex (h : ℕ) := hardFlagIndex h (.inl ())

theorem middleHardAxis (h : ℕ) : packedHardAxis h (middleHardIndex h)=Fin.castAdd h (2:Fin 3) := by
  simp only [packedHardAxis,middleHardIndex,Equiv.symm_apply_apply]
  rfl

theorem softFlagEmbedding_cast (h : ℕ) (i : Fin 2) :
    softFlagEmbedding h i=Fin.castAdd h i.castSucc := Fin.ext rfl

def threeAxisExponent (h x y z : ℕ) : Fin (3+h) →₀ ℕ :=
  Finsupp.single (softFlagEmbedding h 0) x+Finsupp.single (softFlagEmbedding h 1) y+
    Finsupp.single (packedHardAxis h (middleHardIndex h)) z

def tripleSoftSlot (x y z : Fin 4) (h₁ : 1 ≤ x.val+y.val+z.val) (h₃ : x.val+y.val+z.val ≤ 3) : SoftSlot :=
  ⟨![x,y,z],by simpa [softOrder,Fin.sum_univ_succ,Nat.add_assoc] using And.intro h₁ h₃⟩

theorem triple_exponent_slot (h : ℕ) (x y z : Fin 4) (h₁ : 1 ≤ x.val+y.val+z.val) (h₃ : x.val+y.val+z.val ≤ 3)
    (j : Fin (3+h)) : threeAxisExponent h x.val y.val z.val j=slotExponent (.inl (tripleSoftSlot x y z h₁ h₃)) j := by
  refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) j
  · fin_cases k <;> simp [threeAxisExponent,softFlagEmbedding_cast,middleHardAxis,slotExponent,tripleSoftSlot,Finsupp.single_apply]
  · have hn (i : Fin 3) : Fin.castAdd h i ≠ Fin.natAdd 3 k := by
      intro hi
      have hh := congrArg Fin.val hi
      simp only [Fin.val_castAdd,Fin.val_natAdd] at hh
      omega
    simp [threeAxisExponent,softFlagEmbedding_cast,middleHardAxis,slotExponent,Finsupp.single_apply,hn]

theorem three_axis_flag_bound {h d : ℕ} (hd : 3 ≤ 2*d) (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h))
    (F : Form ((3+h)+1) (2*d)) {C r a : ℝ} (hbox : ∀ s : DerivativeSlot h,
      |projectiveTaylorBlock hd p U F (derivativeSlotEmbedding hd s)| ≤ C*jetWidth r a (slotKind s))
    (x y z : Fin 4) (h₁ : 1 ≤ x.val+y.val+z.val) (h₃ : x.val+y.val+z.val ≤ 3) :
    |(fullProjectiveJet p U F).val.coeff (threeAxisExponent h x.val y.val z.val)| ≤
      C*jetWidth r a (softKind (tripleSoftSlot x y z h₁ h₃)) := by
  rw [full_flag_slot_coefficient hd p U F _ _ (triple_exponent_slot h x y z h₁ h₃)]
  exact hbox _

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
