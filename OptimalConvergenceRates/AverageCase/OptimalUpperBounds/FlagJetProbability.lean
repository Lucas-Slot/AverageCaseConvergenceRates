import OptimalConvergenceRates.AverageCase.Kostlan.MovingRationalJets
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FlagBoxes

/-! Probability of a projected rectangle in the projective jet at a fixed point and frame. -/

noncomputable section

open Finset MeasureTheory Set Metric Function
open scoped ENNReal Classical
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem extended_width_product {I J : Type*} [Fintype I] [Fintype J] (e : J ↪ I)
    (w : J → ℝ) (L : ℝ) :
    (∏ i, 2 * Function.extend e w (fun _ ↦ L) i) =
      (∏ j, 2 * w j) * (2 * L) ^ Fintype.card {i // i ∉ range e} := by
  classical
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i ↦ i ∈ range e)]
  congr 1
  · let eqv : {i // i ∈ range e} ≃ J := (Equiv.ofInjective e e.injective).symm
    letI : Fintype {i // i ∈ range e} := Subtype.fintype _
    apply Fintype.prod_equiv eqv
    intro i
    obtain ⟨j, rfl⟩ := (Equiv.ofInjective e e.injective).surjective i
    simp only [e.injective.extend_apply, Equiv.ofInjective_apply, mul_right_inj' (by norm_num : (2 : ℝ) ≠ 0)]
    exact congrArg w ((Equiv.ofInjective e e.injective).symm_apply_apply j).symm
  · have H (i : {i // i ∉ range e}) : Function.extend e w (fun _ ↦ L) i.val = L :=
      Function.extend_apply' _ _ _ i.property
    simp only [H, prod_const, card_univ]

/-- Unconstrained coordinates lie in a bounded cube on the coefficient and frame cutoff.
Only the prescribed independent slots contribute their small widths. -/
theorem projected_jet_box_probability {n d q : ℕ} (hq : q ≤ 2*d) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (J : Type) [Fintype J] (e : J ↪ PoleJetIndex n (2*d) q)
      (w : J → ℝ), (∀ j, 0 ≤ w j) → ∀ (x : Fin n → ℝ) (U : ChartFrame n),
      ‖frameParameters x U‖ ≤ B →
      law (n+1) (2*d) {G | ‖G‖ ≤ B ∧ ∀ j, |projectiveTaylorBlock hq x U G (e j)| ≤ w j} ≤
        ENNReal.ofReal (C * ∏ j, 2*w j) := by
  classical
  let I := PoleJetIndex n (2*d) q
  obtain ⟨A,hA,hprob⟩ := uniform_projectiveTaylorBlock_volume hq B
  obtain ⟨K,hK,hjet⟩ := movingTaylorBlock_bounded n d q B
  let L := max K 1
  have hL : 1 ≤ L := le_max_right .. 
  have h2L : 1 ≤ 2*L := by linarith
  refine ⟨A * (2*L) ^ Fintype.card I, mul_pos hA (pow_pos (by linarith) _), ?_⟩
  intro J _ e w hw x U hB
  let W := Function.extend e w (fun _ ↦ L)
  have hW (i) : 0 ≤ W i := by
    by_cases h : i ∈ range e
    · obtain ⟨j, rfl⟩ := h
      simpa [W, e.injective.extend_apply] using hw j
    · rw [show W i = L from Function.extend_apply' _ _ _ h]
      linarith
  have hsubset : {G | ‖G‖ ≤ B ∧ ∀ j, |projectiveTaylorBlock hq x U G (e j)| ≤ w j} ⊆
      projectiveTaylorBlock hq x U ⁻¹' rectangularBox W := by
    intro G hG
    have hu : ‖(G, (frameParameters x U).1)‖ ≤ B :=
      max_le hG.1 ((norm_fst_le (frameParameters x U)).trans hB)
    have hj := hjet (G, (frameParameters x U).1) hu
    rw [movingTaylorBlock_eq hq] at hj
    have hbound (i) : |projectiveTaylorBlock hq x U G i| ≤ W i := by
      by_cases h : i ∈ range e
      · obtain ⟨j, rfl⟩ := h
        simpa [W, e.injective.extend_apply] using hG.2 j
      · rw [show W i = L from Function.extend_apply' _ _ _ h]
        exact ((norm_le_pi_norm _ i).trans hj).trans (le_max_left ..)
    exact ⟨fun i ↦ (abs_le.mp (hbound i)).1, fun i ↦ (abs_le.mp (hbound i)).2⟩
  apply (measure_mono hsubset).trans
  apply (hprob x U hB _ measurableSet_Icc).trans
  have hv : volume (rectangularBox W) = ENNReal.ofReal (∏ i, 2*W i) := by
    rw [← rectangularBox_volume W hW]
    exact (ofReal_measureReal (by exact measure_Icc_lt_top.ne)).symm
  change ENNReal.ofReal A * volume (rectangularBox W) ≤ _
  rw [hv, extended_width_product e w L, ← ENNReal.ofReal_mul hA.le]
  apply ENNReal.ofReal_le_ofReal
  have hpow := pow_le_pow_right₀ h2L (Fintype.card_subtype_le (fun i : I ↦ i ∉ range e))
  calc _ = (A * (∏ j, 2*w j)) * ((2*L) ^ Fintype.card {i // i ∉ range e}) := by ring
       _ ≤ (A * (∏ j, 2*w j)) * ((2*L) ^ Fintype.card I) :=
         mul_le_mul_of_nonneg_left hpow (mul_nonneg hA.le (prod_nonneg fun j _ ↦ mul_nonneg (by norm_num) (hw j)))
       _ = _ := by ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
