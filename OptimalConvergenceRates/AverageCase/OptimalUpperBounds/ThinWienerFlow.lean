import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ThinWienerField
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ProtectedODE

/-! A full unit of reverse flow measured in the two compressed bidisks.
The terminal parameter estimate is independent of the angular depths. -/

noncomputable section
open Set Metric
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem thin_coordinate_flow {r d : DiskCompression} (hr : 0 < (r:ℝ)) (hd : 0 < (d:ℝ))
    {C ε η : ℝ} (hC : 0 < C) (hη : 0 ≤ η) {U V} (h : ThinInverseBounds r d C U V)
    {P H : WienerPair} (hP : ThinGradientBound r d P ε) (hH : ThinGradientBound r d H η)
    (hs : 16*C*(ε+η) ≤ 1) (tail : BidiskWiener) (hb : 2*C*thinSize r d tail ≤ 1/256)
    (Z : WienerPair) (hZ : ‖Z‖ ≤ 1/2) :
    ∃ γ : ℝ → WienerFlowState, γ 0=(0,Z) ∧ ∀ t ∈ Icc (0:ℝ) 1,
      ‖(γ t).1‖ ≤ (2*C*thinSize r d tail)*t ∧ ‖(γ t).2-Z‖ ≤ (2*C*thinSize r d tail)*t ∧
      HasDerivWithinAt γ (thinReverseField r d U V C P H tail t (γ t)) (Icc 0 1) t := by
  let M := thinSize r d tail
  have hM : 0 ≤ M := (norm_nonneg _).trans (thinSize_controls r d hr hd _).1
  let a : NNReal := 1/256
  let L : NNReal := ⟨2*C*M,by positivity⟩
  let K : NNReal := ⟨C*(20*C*M)*(C⁻¹*8+η)+16*C*M,by positivity⟩
  let X₀ : WienerFlowState := (0,Z)
  have hK : (K : ℝ) = C*(20*C*M)*(C⁻¹*8+η)+16*C*M := rfl
  have hL : (L : ℝ) = 2*C*M := rfl
  let f := thinReverseField r d U V C P H tail
  have hbox (X : WienerFlowState) (hx : X ∈ closedBall X₀ a) : ‖X.1‖ ≤ 1/256 ∧ ‖X.2‖ ≤ 3/4 := by
    have hh := mem_closedBall_iff_norm.mp hx
    have h₁ : ‖X.1-0‖ ≤ (a:ℝ) := (le_max_left .. : ‖X.1-0‖ ≤ ‖X-X₀‖).trans hh
    have h₂ : ‖X.2-Z‖ ≤ (a:ℝ) := (le_max_right .. : ‖X.2-Z‖ ≤ ‖X-X₀‖).trans hh
    have h₃ := norm_add_le (X.2-Z) Z
    rw [sub_add_cancel] at h₃
    norm_num [a] at h₁ h₂
    exact ⟨h₁,by linarith⟩
  obtain ⟨γ,hstart,hγ⟩ := protected_unit_flow (E := WienerFlowState) f X₀ (a := a) (L := L) (K := K) (by exact_mod_cast hb)
    (fun t ht ↦ LipschitzOnWith.of_dist_le_mul fun X hx Y hy ↦ by
      simpa only [hK,f,dist_eq_norm,sub_self,abs_zero,max_eq_right (norm_nonneg _)] using
        thin_reverse_field_difference hr hd hC hη h hP hH hs tail ht ht X Y (hbox _ hx).1 (hbox _ hy).1 (hbox _ hx).2 (hbox _ hy).2)
    (fun X hX ↦ LipschitzOnWith.continuousOn (K := K) (LipschitzOnWith.of_dist_le_mul fun t ht s hs' ↦ by
      simpa only [hK,f,dist_eq_norm,sub_self,norm_zero,max_eq_left (abs_nonneg (t-s)),Real.norm_eq_abs] using
        thin_reverse_field_difference hr hd hC hη h hP hH hs tail ht hs' X X (hbox _ hX).1 (hbox _ hX).1 (hbox _ hX).2 (hbox _ hX).2))
    (fun t ht X hX ↦ thin_reverse_field_bound hr hd hC hη h hP hH hs tail ht X (hbox _ hX).1 ((hbox _ hX).2.trans (by norm_num)))
  refine ⟨γ,hstart,fun t ht ↦ ?_⟩
  obtain ⟨_,hder,hn⟩ := hγ t ht
  have h₁ : ‖(γ t).1-0‖ ≤ (L:ℝ)*t := (le_max_left .. : ‖(γ t).1-0‖ ≤ ‖γ t-X₀‖).trans hn
  exact ⟨by simpa only [hL,sub_zero] using h₁,(le_max_right .. : ‖(γ t).2-Z‖ ≤ ‖γ t-X₀‖).trans hn,hder⟩

theorem thin_reverse_flow {r d : DiskCompression} (hr : 0 < (r:ℝ)) (hd : 0 < (d:ℝ))
    {C ε η : ℝ} (hC : 0 < C) (hη : 0 ≤ η) {U V} (h : ThinInverseBounds r d C U V)
    {P H : WienerPair} (hP : ThinGradientBound r d P ε) (hH : ThinGradientBound r d H η)
    (hs : 16*C*(ε+η) ≤ 1) (tail : BidiskWiener) (hb : 2*C*thinSize r d tail ≤ 1/256)
    (Z : WienerPair) (hZ : ‖Z‖ ≤ 1/2) :
    ∃ γ : ℝ → WienerFlowState, γ 0=(0,Z) ∧ ∀ t ∈ Icc (0:ℝ) 1,
      thinSize r d (γ t).1 ≤ (2*C*thinSize r d tail)*t ∧ ‖(γ t).2-Z‖ ≤ (2*C*thinSize r d tail)*t ∧
      HasDerivWithinAt γ (reverseWienerField U V C P H tail t (γ t)) (Icc 0 1) t := by
  obtain ⟨G,h₀,hG⟩ := thin_coordinate_flow hr hd hC hη h hP hH hs tail hb Z hZ
  let I := thinCoordinates r d
  let L : WienerFlowState →L[ℝ] WienerFlowState :=
    (I.symm.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _)
  refine ⟨L ∘ G,by simp [L,h₀,Function.comp_def],fun t ht ↦ ?_⟩
  obtain ⟨hs₁,hs₂,hder⟩ := hG t ht
  refine ⟨(thinCoordinates_symm_norm ..).le.trans hs₁,hs₂,?_⟩
  have H' := L.hasFDerivAt.comp_hasDerivWithinAt t hder
  simpa [L,I,thinReverseField,reverseWienerField,Function.comp_def] using H'

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
