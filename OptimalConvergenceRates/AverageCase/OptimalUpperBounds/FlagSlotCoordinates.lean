import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FlagJetProbability

/-! Independent monomials for a two-plane inside a three-plane. The hard block
may be empty. Every restricted slot is an actual coordinate of the cubic Taylor jet. -/

noncomputable section

open Finset MeasureTheory Set
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def softOrder (p : Fin 3 → Fin 4) := ∑ i, (p i).val

abbrev SoftSlot := {p : Fin 3 → Fin 4 // 1 ≤ softOrder p ∧ softOrder p ≤ 3}

abbrev DerivativeSlot (h : ℕ) := SoftSlot ⊕ Fin h × Option (Fin 3)

def slotExponent {h : ℕ} (u : DerivativeSlot h) : Fin (3+h) → ℕ :=
  match u with
  | .inl p => Fin.addCases (fun i ↦ (p.val i).val) (fun _ ↦ 0)
  | .inr (j, o) => Fin.addCases (fun i ↦ if o = some i then 1 else 0) (fun i ↦ if i = j then 1 else 0)

theorem slotExponent_order {h : ℕ} (u : DerivativeSlot h) : ∑ i, slotExponent u i ≤ 3 := by
  rcases u with p | ⟨j,o⟩
  · simpa [slotExponent, Fin.sum_univ_add, softOrder] using p.property.2
  · cases o <;> simp [slotExponent, Fin.sum_univ_add]

theorem slotExponent_injective (h : ℕ) : Function.Injective (@slotExponent h) := by
  intro u v huv
  rcases u with p | ⟨j,o⟩ <;> rcases v with q | ⟨k,s⟩
  · congr 1
    apply Subtype.ext
    funext i
    apply Fin.ext
    simpa [slotExponent] using congrFun huv (Fin.castAdd h i)
  · have H := congrFun huv (Fin.natAdd 3 k)
    simp [slotExponent] at H
  · have H := congrFun huv (Fin.natAdd 3 j)
    simp [slotExponent] at H
  · have H := congrFun huv (Fin.natAdd 3 j)
    have h : j = k := by by_contra hn; simp [slotExponent,hn] at H
    subst k
    congr 2
    cases o with
    | none =>
      cases s with
      | none => rfl
      | some b =>
        have H := congrFun huv (Fin.castAdd h b)
        simp [slotExponent] at H
    | some a =>
      have H := congrFun huv (Fin.castAdd h a)
      cases s with
      | none => simp [slotExponent] at H
      | some b =>
        by_cases hab : b = a
        · simp [hab]
        · simp [slotExponent,hab] at H

def derivativeSlotEmbedding {h D : ℕ} (hD : 3 ≤ D) : DerivativeSlot h ↪ PoleJetIndex (3+h) D 3 where
  toFun u := ⟨poleTaylorIndex (slotExponent u) ((slotExponent_order u).trans hD),
    by simpa using slotExponent_order u⟩
  inj' u v h := by
    apply slotExponent_injective
    funext i
    simpa using congrArg (fun a : PoleJetIndex _ D 3 ↦ (a.val.val i.castSucc).val) h

def softKind (p : SoftSlot) : Fin 10 :=
  if softOrder p.val = 1 then (if p.val 2 = 0 then 0 else 1)
  else if softOrder p.val = 2 then (if p.val 2 = 0 then 3 else if p.val 2 = 1 then 4 else 6)
  else if p.val 2 = 0 then 8 else 9

def hardKind : Option (Fin 3) → Fin 10
  | none => 2
  | some i => if i = 2 then 7 else 5

def slotKind {h : ℕ} : DerivativeSlot h → Fin 10
  | .inl p => softKind p
  | .inr (_,o) => hardKind o

private theorem softKind_card (i : Fin 10) :
    (univ.filter fun p : SoftSlot ↦ softKind p = i).card = (![2,1,0,3,2,0,1,0,4,6] : Fin 10 → ℕ) i := by
  fin_cases i <;> decide

/-- All ten blocks have their prescribed dimensions, now counted in the actual
independent derivative coordinates. -/
theorem derivative_slot_product (h : ℕ) (v : Fin 10 → ℝ) :
    ∏ j : DerivativeSlot h, v (slotKind j) = ∏ j : FlagJetSlots h, v j.1 := by
  have H := Finset.prod_fiberwise' (univ : Finset SoftSlot) softKind v
  simp only [prod_const, softKind_card] at H
  rw [Fintype.prod_sum_type]
  change (∏ p : SoftSlot, v (softKind p)) * (∏ j : Fin h × Option (Fin 3), v (hardKind j.2)) = _
  rw [← H, Fintype.prod_prod_type, Fintype.prod_sigma]
  simp only [prod_const, card_univ, Fintype.card_fin]
  simp [Fintype.prod_option, hardKind, Fin.prod_univ_succ, jetMultiplicity, pow_add, pow_mul,
    mul_pow]
  ring

/-- The probability of the enlarged cubic jet rectangle at a fixed bounded frame. -/
theorem cubic_flag_probability {h d : ℕ} (hd : 3 ≤ 2*d) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r a A : ℝ), 0 ≤ r → 0 ≤ a → 0 ≤ A →
      ∀ (x : Fin (3+h) → ℝ) (U : ChartFrame (3+h)), ‖frameParameters x U‖ ≤ B →
      law ((3+h)+1) (2*d) {G | ‖G‖ ≤ B ∧ ∀ j : DerivativeSlot h,
        |projectiveTaylorBlock hd x U G (derivativeSlotEmbedding hd j)| ≤ A*jetWidth r a (slotKind j)} ≤
        ENNReal.ofReal (C * ((2*A)^Fintype.card (FlagJetSlots h) * r^(20+4*h)*a^(11+h))) := by
  obtain ⟨C,hC,H⟩ := projected_jet_box_probability hd B
  refine ⟨C,hC,?_⟩
  intro r a A hr ha hA x U hx
  have hw (i : Fin 10) : 0 ≤ A*jetWidth r a i := by
    fin_cases i <;> simp [jetWidth] <;> positivity
  apply (H _ (derivativeSlotEmbedding hd) _ (fun j ↦ hw (slotKind j)) x U hx).trans_eq
  congr 2
  rw [derivative_slot_product h (fun i ↦ 2*(A*jetWidth r a i))]
  rw [← rectangularBox_volume (fun j : FlagJetSlots h ↦ A * jetWidth r a j.1) (fun j ↦ hw j.1)]
  exact flag_jet_box_volume h hr ha hA

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
