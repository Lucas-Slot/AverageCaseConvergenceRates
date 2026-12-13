import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FlagTensorSlotReadout

/-! Rotating the sampled Taylor box at a bounded affine flag. The only omitted
entries are unrestricted outer Hessians and cubics containing an outer axis.
Their bounds follow from the shared uniform Taylor block estimate. -/

noncomputable section

open Finset
open OptimalConvergenceRates.AverageCase.Kostlan

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem flag_box_full_tensors (h d : ℕ) (hd : 3 ≤ 2*d) {C : ℝ} (hC : 0 ≤ C) (Z : ℝ) :
    ∃ D ≥ 0, ∀ {r a : ℝ}, 0 ≤ r → 0 ≤ a →
      ∀ (F : Form ((3+h)+1) (2*d)) (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h)),
      ‖F‖ ≤ Z → ‖frameParameters p U‖ ≤ Z →
      (∀ s : DerivativeSlot h, |projectiveTaylorBlock hd p U F
        (derivativeSlotEmbedding hd s)| ≤ C*jetWidth r a (slotKind s)) →
      let f (z : Fin (3+h) → ℝ) := affineProjectiveValue F (p+U z)
      let w := chartAxisWeight (h := h) r a
      (∀ i, |tensorComponent f (firstAxis i) 0| ≤ D*r^2*w i) ∧
      (∀ i j, |tensorComponent f (secondAxes i j) 0| ≤ D*w i*w j) ∧
      (∀ i j k, |tensorComponent f (thirdAxes i j k) 0| ≤ D*(w i+w j+w k)) := by
  obtain ⟨K,hK,hu⟩ := movingTaylorBlock_bounded (3+h) d 3 Z
  let D := max (6*C) (6*K)
  have hc : 6*C ≤ D := le_max_left ..
  have hD : 0 ≤ D := (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) hC).trans hc
  refine ⟨D,hD,?_⟩
  intro r a hr ha F p U hF hU hbox f w
  have hfull := hu (F,(frameParameters p U).1) (by
    change max ‖F‖ ‖(frameParameters p U).1‖ ≤ Z
    exact max_le hF ((le_max_left ‖(frameParameters p U).1‖ ‖(frameParameters p U).2‖).trans hU))
  rw [movingTaylorBlock_eq hd] at hfull
  have hunif {k : ℕ} (hk : k ≤ 3) (I : Fin k → Fin (3+h)) : |tensorComponent f I 0| ≤ D := by
    refine (tensorComponent_le_partialJet hd hk F p U I).trans (le_trans ?_ (le_max_right ..))
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 6)
    exact (norm_le_pi_norm _ _).trans hfull
  obtain ⟨h₁,h₂,h₃⟩ := first_three_axis_tensor_bounds hd F p U hC hr ha hbox
  have hard := outer_axis_tensor_bounds hd F p U hbox
  have hw (i : Fin (3+h)) : 0 ≤ w i := by
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · by_cases hj : j=2 <;> simp [w, chartAxisWeight, hj, hr, ha]
    · simp [w, chartAxisWeight]
  have hw' (j : Fin h) : w (Fin.natAdd 3 j) = 1 := by simp [w, chartAxisWeight]
  have lift₁ (i) (hi : |tensorComponent f (firstAxis i) 0| ≤ 6*C*r^2*w i) :=
    hi.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg r)) (hw i))
  have lift₂ (i j) (hi : |tensorComponent f (secondAxes i j) 0| ≤ 6*C*w i*w j) :=
    hi.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (hw i)) (hw j))
  have rest (i j k : Fin (3+h)) (hw₁ : 1 ≤ w i+w j+w k) :=
    (hunif (by decide : 3 ≤ 3) (thirdAxes i j k)).trans (le_mul_of_one_le_right hD hw₁)
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_, fun i j k ↦ ?_⟩
  · refine Fin.addCases (fun i ↦ lift₁ _ (h₁ i)) (fun t ↦ lift₁ _ ?_) i
    simpa only [hw', mul_one] using (hard t).1
  · refine Fin.addCases (fun i ↦ ?_) (fun t ↦ ?_) i
    · refine Fin.addCases (fun j ↦ lift₂ _ _ (h₂ i j)) (fun t ↦ lift₂ _ _ ?_) j
      simpa only [hw', mul_one] using ((hard t).2 i).1
    · refine Fin.addCases (fun i ↦ lift₂ _ _ ?_) (fun u ↦ ?_) j
      · simpa only [hw', mul_one] using ((hard t).2 i).2
      · simpa only [hw', mul_one] using hunif (by decide : 2 ≤ 3) (secondAxes (Fin.natAdd 3 t) (Fin.natAdd 3 u))
  · refine Fin.addCases (fun i ↦ ?_) (fun t ↦ rest _ _ _ ?_) i
    · refine Fin.addCases (fun j ↦ ?_) (fun t ↦ rest _ _ _ ?_) j
      · refine Fin.addCases (fun k ↦ ?_) (fun t ↦ rest _ _ _ ?_) k
        · exact (h₃ i j k).trans (mul_le_mul_of_nonneg_right hc (add_nonneg (add_nonneg (hw _) (hw _)) (hw _)))
        · rw [hw']
          linarith only [hw (Fin.castAdd h i), hw (Fin.castAdd h j)]
      · rw [hw']
        linarith only [hw (Fin.castAdd h i), hw k]
    · rw [hw']
      linarith only [hw j, hw k]

/-- Every raw sampled box at a bounded flag supplies the corresponding box at
each of the five rotated flags, with a fixed constant for all scales and forms. -/
theorem quartic_rotated_flag_box (h d : ℕ) (hd : 3 ≤ 2*d) {C : ℝ} (hC : 0 ≤ C) (Z : ℝ) :
    ∃ D ≥ 0, ∀ {r a : ℝ}, 0 ≤ r → r ≤ a →
      ∀ (F : Form ((3+h)+1) (2*d)) (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h)),
      ‖F‖ ≤ Z → ‖frameParameters p U‖ ≤ Z →
      (∀ s : DerivativeSlot h, |projectiveTaylorBlock hd p U F
        (derivativeSlotEmbedding hd s)| ≤ C*jetWidth r a (slotKind s)) → ∀ i : Fin 5,
      ∀ s : DerivativeSlot h, |projectiveTaylorBlock hd p ((softFlagRotation h (quarticTestRotation i)).trans U)
        F (derivativeSlotEmbedding hd s)| ≤ D*jetWidth r a (slotKind s) := by
  obtain ⟨D, hD, hread⟩ := flag_box_full_tensors h d hd hC Z
  refine ⟨3*((3+h : ℕ) : ℝ)^3*D, by positivity, ?_⟩
  intro r a hr hra F p U hF hU hbox i
  obtain ⟨h₁,h₂,h₃⟩ := hread hr (hr.trans hra) F p U hF hU hbox
  exact quartic_rotated_slots_of_tensors hd F p U hr hra hD i h₁ h₂ h₃

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
