import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.AffineMixedWindowHeight

/-! The two physical mixed slots impose a fifth-order constraint in the fixed
direction `(e,1)`. The other flag coordinates remain available for the
joint density of the two slopes and twelve nonlinear rows. -/

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def verticalFifthRemainder {h d : ℕ} (hd : 4 ≤ 2*d) (D : MvPolynomial (Fin (3+h)) ℝ)
    (e H l B ε : ℝ) (Y : Set (VerticalFlagComplement h hd → ℝ)) :
    Set (slopeJetRemainder hd (softFlagEmbedding h) → ℝ) :=
  {z | let j := middleHardIndex h
       let m := splitMixedPair hd (softFlagEmbedding h) 1 (packedHardAxis h j) (packedHardAxis_outside j) z
       let J := verticalFlagPolynomial h hd m.2
       m.2 ∈ Y ∧ mixedHardAdmissible J j H l ∧
         m.1 ∈ rawFifthWindow d D J 1 j ![e,1] l B ε}

theorem verticalFifthRemainder_mono_tol {h d : ℕ} (hd : 4 ≤ 2*d) (D : MvPolynomial (Fin (3+h)) ℝ)
    (e H l B : ℝ) {ε ε' : ℝ} (hε : ε ≤ ε') (Y : Set (VerticalFlagComplement h hd → ℝ)) :
    verticalFifthRemainder hd D e H l B ε Y ⊆ verticalFifthRemainder hd D e H l B ε' Y := by
  intro z hz
  exact ⟨hz.1,hz.2.1,hz.2.2.1,hz.2.2.2.1,hz.2.2.2.2.trans hε⟩

theorem measurableSet_verticalFifthRemainder_family {Ω : Type*} [MeasurableSpace Ω] {h d : ℕ}
    (hd : 4 ≤ 2*d) {D : Ω → MvPolynomial (Fin (3+h)) ℝ} (hD : MeasurableDenominatorCoefficients D)
    {z : Ω → slopeJetRemainder hd (softFlagEmbedding h) → ℝ} (hz : Measurable z)
    (e H l B ε : ℝ) {Y : Set (VerticalFlagComplement h hd → ℝ)} (hY : MeasurableSet Y) :
    MeasurableSet {ω | z ω ∈ verticalFifthRemainder hd (D ω) e H l B ε Y} := by
  let j := middleHardIndex h
  let E := splitMixedPair hd (softFlagEmbedding h) 1 (packedHardAxis h j) (packedHardAxis_outside j)
  have he := E.measurable.comp hz
  have hb := measurable_snd.comp he
  exact (hY.preimage hb).inter (((measurableSet_mixedHardAdmissible hd j H l).preimage hb).inter
    (measurableSet_mixedFifthWindow_family hd hD j hb measurable_const (measurable_fst.comp he) l B ε))

/-- The extra physical fifth costs one tolerance and one logarithm. The inverse
mixed-slot determinant is uniform in the shear because the vertical component is one. -/
theorem verticalFifthRemainder_volume {h d : ℕ} (hd : 4 ≤ 2*d) (D : MvPolynomial (Fin (3+h)) ℝ)
    (e : ℝ) {H l B ε θ : ℝ} (hH : 0 < H) (hl : 0 < l) (hB : 0 ≤ B)
    (hε : 0 < ε) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hθ' : θ ≤ H*ε)
    {Y : Set (VerticalFlagComplement h hd → ℝ)} (hY : MeasurableSet Y) :
    volume (verticalFifthRemainder hd D e H l B ε Y) ≤
      ENNReal.ofReal (l*(4*(max 1 B)^2)*(H*ε)*(1+Real.log θ⁻¹))*volume Y := by
  classical
  let j := middleHardIndex h
  let M := splitMixedPair hd (softFlagEmbedding h) 1 (packedHardAxis h j) (packedHardAxis_outside j)
  let W : Set ((Fin 2 → ℝ) × (VerticalFlagComplement h hd → ℝ)) :=
    {m | let J := verticalFlagPolynomial h hd m.2
         m.2 ∈ Y ∧ mixedHardAdmissible J j H l ∧ m.1 ∈ rawFifthWindow d D J 1 j ![e,1] l B ε}
  have hw : MeasurableSet W := (hY.preimage measurable_snd).inter
    (((measurableSet_mixedHardAdmissible hd j H l).preimage measurable_snd).inter
      (measurableSet_mixedFifthWindow hd D j measurable_snd measurable_const measurable_fst l B ε))
  let cap := ENNReal.ofReal (l*(4*(max 1 B)^2)*(H*ε)*(1+Real.log θ⁻¹))
  change volume (M ⁻¹' W) ≤ cap * volume Y
  rw [(splitMixedPair_preserving hd (softFlagEmbedding h) 1 _ _).measure_preimage_equiv W,
    Measure.volume_eq_prod,Measure.prod_apply_symm hw]
  apply (lintegral_mono (g := Y.indicator (fun _ ↦ cap)) ?_).trans_eq (lintegral_indicator_const hY cap)
  intro b
  change volume ((fun m ↦ (m,b)) ⁻¹' W) ≤ Y.indicator (fun _ ↦ cap) b
  let J := verticalFlagPolynomial h hd b
  by_cases hb : b ∈ Y
  · rw [indicator_of_mem hb]
    by_cases hh : mixedHardAdmissible J j H l
    · have hsub : (fun m ↦ (m,b)) ⁻¹' W ⊆ rawFifthWindow d D J 1 j ![e,1] l B ε := fun _ hz ↦ hz.2.2
      apply (measure_mono hsub).trans
      simpa only [one_pow,div_one] using raw_mixed_fifth_log_bound d D J 1 j ![e,1] hl hB hH
        (η := 1) zero_lt_one (by norm_num) hε hθ hθ₁ (by simpa only [one_pow,div_one] using hθ')
        hh.1 hh.2
    · have hempty : (fun m ↦ (m,b)) ⁻¹' W = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hz ↦ hh hz.2.1
      rw [hempty,measure_empty]
      exact bot_le
  · have hempty : (fun m ↦ (m,b)) ⁻¹' W = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hz ↦ hb hz.1
    rw [hempty,measure_empty]
    exact bot_le

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
