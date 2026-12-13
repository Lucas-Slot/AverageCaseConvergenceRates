import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerGradientDivision
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! Neumann inversion for the deformed gradient, with separate bounds for
the low quartic correction and the two components of the spatial field. -/

noncomputable section

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem small_operator_inverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (D : E →L[ℝ] E) (hd : ‖D‖ ≤ 1/2) :
    ∃ V : E →L[ℝ] E, ‖V‖ ≤ 2 ∧ ∀ x, V x + D (V x) = x := by
  let V := ∑' k : ℕ, (-D)^k
  have hn : ‖-D‖ < 1 := by rw [norm_neg]; linarith
  have hnorm := tsum_geometric_le_of_norm_lt_one (-D) hn
  have h₁ : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hi : (1-‖D‖)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div,div_le_iff₀ (by linarith : 0 < 1-‖D‖)]
    linarith
  have he := mul_neg_geom_series (-D) hn
  rw [sub_neg_eq_add] at he
  refine ⟨V,?_,?_⟩
  · rw [norm_neg] at hnorm
    dsimp [V]
    linarith
  · intro x
    exact (congrArg (fun L : E →L[ℝ] E ↦ L x) he : (1+D) (V x) = x)

theorem perturbed_wiener_division (g₁ g₂ e₁ e₂ : BidiskWiener) (U V : BidiskWiener →L[ℝ] BidiskWiener)
    {C : ℝ} (hC : 0 ≤ C) (hU : ‖U‖ ≤ C) (hV : ‖V‖ ≤ C)
    (huv : ∀ F, wienerMul g₁ (U F)+wienerMul g₂ (V F)+wienerLow F=F)
    (he : (‖e₁‖+‖e₂‖)*C ≤ 1/2) :
    ∃ J : BidiskWiener →L[ℝ] BidiskWiener, ‖J‖ ≤ 2 ∧ ∀ F,
      wienerMul (g₁+e₁) (U (J F))+wienerMul (g₂+e₂) (V (J F))+wienerLow (J F) = F ∧
      ‖wienerLow (J F)‖ ≤ 2*‖F‖ ∧ ‖U (J F)‖ ≤ 2*C*‖F‖ ∧ ‖V (J F)‖ ≤ 2*C*‖F‖ := by
  let D := (wienerMul e₁).comp U + (wienerMul e₂).comp V
  have hmul (e : BidiskWiener) : ‖wienerMul e‖ ≤ ‖e‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (wienerMul_bound e)
  have hc (e : BidiskWiener) (T : BidiskWiener →L[ℝ] BidiskWiener) (hT : ‖T‖ ≤ C) :
      ‖(wienerMul e).comp T‖ ≤ ‖e‖*C :=
    ((wienerMul e).opNorm_comp_le T).trans (mul_le_mul (hmul e) hT (norm_nonneg _) (norm_nonneg _))
  have hd : ‖D‖ ≤ 1/2 := by
    apply (norm_add_le ..).trans
    linarith [hc e₁ U hU,hc e₂ V hV,show (‖e₁‖+‖e₂‖)*C = ‖e₁‖*C+‖e₂‖*C by ring]
  obtain ⟨J,hJ,hid⟩ := small_operator_inverse D hd
  refine ⟨J,hJ,?_⟩
  intro F
  have hJF : ‖J F‖ ≤ 2*‖F‖ := (J.le_opNorm F).trans (mul_le_mul_of_nonneg_right hJ (norm_nonneg _))
  have hv' (T : BidiskWiener →L[ℝ] BidiskWiener) (hT : ‖T‖ ≤ C) : ‖T (J F)‖ ≤ 2*C*‖F‖ :=
    (T.le_opNorm _).trans ((mul_le_mul hT hJF (norm_nonneg _) hC).trans_eq (by ring))
  refine ⟨?_,((wienerLow.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) wienerLow_norm)).trans hJF,
    hv' U hU,hv' V hV⟩
  rw [map_add,map_add]
  simp only [ContinuousLinearMap.add_apply]
  have H := hid F
  change J F + (wienerMul e₁ (U (J F))+wienerMul e₂ (V (J F))) = F at H
  calc _ = (wienerMul g₁ (U (J F))+wienerMul g₂ (V (J F))+wienerLow (J F)) +
          (wienerMul e₁ (U (J F))+wienerMul e₂ (V (J F))) := by abel
       _ = F := by rw [huv]; exact H

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
