import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.MixedComplementFlagVolume
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ProjectedRawJetVolume

/-! The volume left in the original flag coordinates after observing the two soft slopes
and twelve nonlinear Taylor coefficients. The mixed cubic contributes one power of the
parent scale in addition to the widths of the retained flag slots. -/

noncomputable section

open Set MeasureTheory Finset
open scoped ENNReal Classical
open OptimalConvergenceRates.AverageCase.Kostlan

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem small_quartic_flag_window (h d : ℕ) (hd : 4 ≤ 2 * d) (Z : ℝ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {r l : ℝ}, 0 ≤ r → r ≤ 1 → 0 ≤ l →
      ∃ Y : Set (slopeJetRemainder hd (softFlagEmbedding h) → ℝ), MeasurableSet Y ∧
        volume Y = ENNReal.ofReal (D * r ^ (4 + 4 * h) * l ^ (11 + h)) ∧
        ∀ (p : Fin (3 + h) → ℝ) (U : ChartFrame (3 + h)) (F : Form ((3 + h) + 1) (2 * d)),
          ‖F‖ ≤ Z → ‖frameParameters p U‖ ≤ Z → ∀ {a : ℝ}, 0 ≤ a → a ≤ 2 * l →
          (∀ i : DerivativeSlot h, |projectiveTaylorBlock (by omega : 3 ≤ 2 * d) p U F
            (derivativeSlotEmbedding (by omega) i)| ≤ C * jetWidth r a (slotKind i)) →
          (slopeNonlinearBlocks hd p U F).2 ∈ Y := by
  obtain ⟨K, hK, H⟩ := sampled_retained_flag_window h d hd Z
  obtain ⟨K', hK', H'⟩ := movingTaylorBlock_bounded (3 + h) d (2 * d) Z
  let e := softFlagEmbedding h
  let j := middleHardIndex h
  let E := splitMixedPair hd e 1 (packedHardAxis h j) (packedHardAxis_outside j)
  let A := (2 * K) ^ Fintype.card {i // i ∉ range (retainedFlagEmbedding (h := h) hd)} *
    (2 * (4 * C)) ^ Fintype.card (MixedComplementFlagSlot h)
  refine ⟨8 * C * K' * A, by dsimp [A]; positivity, ?_⟩
  intro r l hr hr₁ hl
  let w : Fin 2 → ℝ := ![2 * C * l, K']
  let Y := retainedFlagWindow h hd r l (4 * C) K
  have hw (i : Fin 2) : 0 ≤ w i := by
    fin_cases i <;> simp [w] <;> positivity
  have he : MeasurePreserving E volume volume :=
    splitMixedPair_preserving hd e 1 (packedHardAxis h j) (packedHardAxis_outside j)
  refine ⟨E ⁻¹' (rectangularBox w ×ˢ Y), (measurableSet_Icc.prod measurableSet_Icc).preimage E.measurable,
    ?_, ?_⟩
  · rw [he.measure_preimage_equiv, Measure.volume_eq_prod, Measure.prod_prod,
      volume_rectangularBox _ hw, retained_flag_window_volume h hd hr hl (by positivity) hK.le,
      ← ENNReal.ofReal_mul (Finset.prod_nonneg (fun i _ ↦ mul_nonneg (by norm_num) (hw i)))]
    congr 1
    simp only [w, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      show 11 + h = (10 + h) + 1 by omega, pow_succ]
    dsimp only [A]
    ring
  · intro p U F hF hp a ha hal hbox
    let m := E (slopeNonlinearBlocks hd p U F).2
    have hc : |m.1 0| ≤ C * a := (sampled_fifth_flag_widths hd p U F hC hr hr₁ hbox 1).2.2.1
    have hj := H' (F, (frameParameters p U).1) (max_le hF ((norm_fst_le _).trans hp))
    rw [movingTaylorBlock_eq (le_refl (2 * d))] at hj
    have hq : |m.1 1| ≤ K' :=
      (norm_le_pi_norm (projectiveTaylorBlock le_rfl p U F) _).trans hj
    have hm (i : Fin 2) : |m.1 i| ≤ w i := by
      fin_cases i
      · change |m.1 0| ≤ 2 * C * l
        exact hc.trans ((mul_le_mul_of_nonneg_left hal hC).trans_eq (by ring))
      · exact hq
    exact ⟨⟨fun i ↦ (abs_le.mp (hm i)).1, fun i ↦ (abs_le.mp (hm i)).2⟩,
      H p U F hF hp hr hl ha hal hC hbox⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
