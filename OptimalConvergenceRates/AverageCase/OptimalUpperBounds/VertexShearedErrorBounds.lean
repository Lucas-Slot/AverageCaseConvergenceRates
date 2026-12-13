import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexWeakRemainder

/-! Separate axis and bulk budgets for the two tests on the same Taylor frame. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem vertex_sheared_error_bounds {a γ T : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ) (hT : 4 ≤ T)
    (c : ℕ → ℕ → ℝ) (U V : BidiskWiener)
    (hrect : 4/γ+(|vertexShearOffset a c|+4*|vertexShearSlope a c|) ≤ T) :
    let S := |vertexShearOffset a c|+4*|vertexShearSlope a c|
    let W := |c 0 1| *T+(|c 0 3|+|c 0 4|+|c 0 5|)*T^5
    let C := γ^2*a*(W+|c 0 2| *T^2+‖U‖)
    let H := γ^2*a*(W+‖U‖)+|a*c 0 2| *(γ^2*S^2+8*γ*S)
    let B := 4*γ^2*a*‖V‖
    let E := vertexContactError a γ T c U V
    let F := vertexTransverseError a γ T c U V
    ‖wienerVertical E‖ ≤ C ∧ ‖E‖ ≤ C+B ∧
    ‖wienerVertical F‖ ≤ H ∧ ‖F‖ ≤ H+32*γ*|vertexNeck a c|+B := by
  intro S W C H B E F
  let s := vertexShearOffset a c
  let d := vertexShearSlope a c
  let Y := vertexOrdinate γ s d
  let R := vertexWeakResidual c Y
  let A := (γ^2*a) • (R + c 0 2 • wienerPow Y 2)
  let J := (γ^2*a) • R + vertexQuadraticCross (a*c 0 2) γ s d
  let I := (32*γ*vertexNeck a c) • seriesMonomial (1,1)
  let D := vertexTailPullback a γ T s d U V
  have ht : 1 ≤ T := by linarith
  have hY : ‖Y‖ ≤ T := (vertexOrdinate_norm hγ s d).trans hrect
  have hZ := vertexSubstitution_norm hT hγ hrect
  have hW : ‖R‖ ≤ W := vertexWeakResidual_bound c Y ht hY
  have hY₂ := (wienerPow_bound Y 2).trans (pow_le_pow_left₀ (norm_nonneg _) hY 2)
  have hc : 0 ≤ γ^2*a := by positivity
  have hA : ‖A‖ ≤ γ^2*a*(W+|c 0 2| *T^2) := by
    change ‖(γ^2*a) • _‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg hc]
    apply mul_le_mul_of_nonneg_left _ hc
    apply (norm_add_le ..).trans (add_le_add hW ?_)
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hY₂ (abs_nonneg _)
  have hJ : ‖J‖ ≤ γ^2*a*W+|a*c 0 2| *(γ^2*S^2+8*γ*S) := by
    apply (norm_add_le ..).trans
    apply add_le_add _ (vertexQuadraticCross_bound (a*c 0 2) s d hγ.le)
    rw [norm_smul,Real.norm_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left hW hc
  have hI : ‖I‖ = 32*γ*|vertexNeck a c| := by
    simp [I,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos hγ]
  have hi : wienerVertical I = 0 := by simp [I]
  obtain ⟨hb,hv⟩ := vertexTailPullback_bounds ha hZ U V
  change ‖D‖ ≤ _ at hb
  change ‖wienerVertical D‖ ≤ _ at hv
  have ax (G : BidiskWiener) : ‖wienerVertical G‖ ≤ ‖G‖ :=
    (wienerVertical.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) wienerVertical_norm)
  change ‖wienerVertical (A+D)‖ ≤ C ∧ ‖A+D‖ ≤ C+B ∧
    ‖wienerVertical (J+I+D)‖ ≤ H ∧ ‖J+I+D‖ ≤ H+32*γ*|vertexNeck a c|+B
  simp only [map_add,hi,add_zero]
  dsimp only [C,H,B]
  refine ⟨?_,?_,?_,?_⟩
  · apply (norm_add_le ..).trans
    linarith only [(ax A).trans hA,hv]
  · apply (norm_add_le ..).trans
    linarith only [hA,hb]
  · apply (norm_add_le ..).trans
    linarith only [(ax J).trans hJ,hv]
  · grw [norm_add_le,norm_add_le,hJ,hI,hb]
    ring_nf <;> exact le_rfl

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
