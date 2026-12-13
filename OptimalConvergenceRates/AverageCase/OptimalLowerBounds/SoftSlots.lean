import OptimalConvergenceRates.AverageCase.OptimalLowerBounds.AnisotropicBox

/-! The three soft linear, six quadratic and seven mixed cubic slots in every
ambient dimension and degree. -/

noncomputable section

open Finset
namespace OptimalConvergenceRates.AverageCase.OptimalLowerBounds

open Kostlan

private def tripleDegree (v : Fin 3 → Fin 4) : ℕ := ∑ i, (v i).val

private def goodTriple (v : Fin 3 → Fin 4) : Prop :=
  0 < tripleDegree v ∧ tripleDegree v ≤ 3 ∧ (tripleDegree v = 3 → ∀ i, (v i).val ≠ 3)

private instance (v : Fin 3 → Fin 4) : Decidable (goodTriple v) := by
  unfold goodTriple
  infer_instance

private abbrev Triple := {v : Fin 3 → Fin 4 // goodTriple v}

private theorem slot_degree_decomp {h D : ℕ} (a : MonomialIndex (4+h) D) :
    (a.1 ((0 : Fin 4).castAdd h)).val + softDegree a + normalDegree a = D := by
  simpa only [Fin.sum_univ_add, softDegree, normalDegree, Fin.sum_univ_succ (n := 3)] using a.2

private def tripleSlot {h D : ℕ} (hD : 4 ≤ D) (v : Triple) : MonomialIndex (4+h) D :=
  ⟨Fin.append (Fin.cons (⟨D-tripleDegree v.1, by omega⟩ : Fin (D+1))
    (fun i ↦ ⟨(v.1 i).val, by have := (v.1 i).isLt; omega⟩)) (fun _ ↦ 0), by
    rw [Fin.sum_univ_add, Fin.sum_univ_succ]
    simp only [Fin.append_left, Fin.append_right, Fin.cons_zero, Fin.cons_succ,
      Fin.val_zero, sum_const_zero, add_zero]
    change D-tripleDegree v.1 + tripleDegree v.1 = D
    have := v.2.2.1
    omega⟩

private theorem softDegree_tripleSlot {h D : ℕ} (hD : 4 ≤ D) (v : Triple) :
    softDegree (tripleSlot (h := h) hD v) = tripleDegree v.1 := by
  simp [softDegree, tripleDegree, tripleSlot]

private theorem normalDegree_tripleSlot {h D : ℕ} (hD : 4 ≤ D) (v : Triple) :
    normalDegree (tripleSlot (h := h) hD v) = 0 := by simp [normalDegree, tripleSlot]

private abbrev Retained (h D : ℕ) := {a : MonomialIndex (4+h) D // retained a}
private abbrev Shrinking (h D : ℕ) := {a : Retained h D // 0 < widthExponent a.1}

private theorem shrinking_degrees {h D : ℕ} (a : Shrinking h D) :
    normalDegree a.1.1 = 0 ∧ softDegree a.1.1 < 4 := by
  have ha := a.2
  unfold widthExponent at ha
  split_ifs at ha with hn
  · exact ⟨hn, by omega⟩
  · omega

private def slotTriple {h D : ℕ} (a : Shrinking h D) : Triple := by
  have hd := shrinking_degrees a
  let v (i : Fin 3) : Fin 4 := ⟨(a.1.1.1 (i.succ.castAdd h)).val, by
    have hi := single_le_sum (f := fun i : Fin 3 ↦ (a.1.1.1 (i.succ.castAdd h)).val)
      (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
    exact hi.trans_lt hd.2⟩
  have ht := a.1.2.1 hd.1
  exact ⟨v, ht.1, by change softDegree a.1.1 ≤ 3; omega, ht.2⟩

private def slotsEquiv {h D : ℕ} (hD : 4 ≤ D) : Shrinking h D ≃ Triple where
  toFun := slotTriple
  invFun v := ⟨⟨tripleSlot hD v, by
    simp only [retained, softDegree_tripleSlot, normalDegree_tripleSlot]
    exact ⟨fun _ ↦ ⟨v.2.1, fun hj i ↦ by simpa [tripleSlot] using v.2.2.2 hj i⟩, by omega⟩⟩, by
    simp only [widthExponent, normalDegree_tripleSlot, if_true, softDegree_tripleSlot]
    have := v.2.2.1
    omega⟩
  right_inv v := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    simp [slotTriple, tripleSlot]
  left_inv a := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext i
    apply Fin.ext
    have hd := shrinking_degrees a
    have hsum := slot_degree_decomp a.1.1
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · refine Fin.cases ?_ (fun j ↦ ?_) j
      · simp only [tripleSlot, Fin.append_left, Fin.cons_zero]
        change D - softDegree a.1.1 = _
        omega
      · simp [tripleSlot, slotTriple]
    · simp only [tripleSlot, Fin.append_right, Fin.val_zero]
      have hi := single_le_sum (f := fun j : Fin h ↦ (a.1.1.1 (Fin.natAdd 4 j)).val)
        (fun _ _ ↦ Nat.zero_le _) (mem_univ j)
      change _ ≤ normalDegree a.1.1 at hi
      omega

set_option maxRecDepth 8192 in
private theorem triple_weight_sum : ∑ v : Triple, (4 - tripleDegree v.1) = 28 := by decide

/-- The box volume loses exactly twenty-eight powers of the radius in all dimensions. -/
theorem sum_widthExponent {h D : ℕ} (hD : 4 ≤ D) :
    ∑ a : {a : MonomialIndex (4+h) D // retained a}, widthExponent a.1 = 28 := by
  classical
  calc _ = ∑ a : Shrinking h D, widthExponent a.1.1 := by
          let p (a : Retained h D) := 0 < widthExponent a.1
          have hh := Fintype.sum_subtype_add_sum_subtype p (fun a ↦ widthExponent a.1)
          have hz : ∑ a : {a : Retained h D // ¬ p a}, widthExponent a.1.1 = 0 :=
            sum_eq_zero fun a _ ↦ Nat.eq_zero_of_not_pos a.2
          rw [hz, add_zero] at hh
          exact hh.symm
       _ = ∑ v : Triple, (4 - tripleDegree v.1) := by
          apply Fintype.sum_equiv (slotsEquiv hD)
          intro a
          change widthExponent a.1.1 = 4 - softDegree a.1.1
          simp [widthExponent, (shrinking_degrees a).1]
       _ = 28 := triple_weight_sum

end OptimalConvergenceRates.AverageCase.OptimalLowerBounds
