import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalFlagFifthWidths

/-! The diagonal hard curvature and positive definiteness on a fixed
complement follow from any sampled member of the mixed and pure slice. -/

noncomputable section

open MvPolynomial
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem packedHardAxis_injective (h : ℕ) : Function.Injective (packedHardAxis h) := by
  intro i j he
  exact (hardFlagIndex h).symm.injective (Sum.inr.inj ((flagAxisEquiv h).injective he))

theorem flagRealPacking_hard_single {h : ℕ} (j : Fin (1+h)) :
    flagRealPacking h (0,Pi.single j 1)=Pi.single (packedHardAxis h j) 1 := by
  ext1 z
  obtain ⟨s,rfl⟩ := (flagAxisEquiv h).surjective z
  cases s with
  | inl k =>
    have hn : softFlagEmbedding h k ≠ packedHardAxis h j := fun he ↦ packedHardAxis_outside j ⟨k,he⟩
    change flagRealPacking h _ (softFlagEmbedding h k)=(Pi.single (packedHardAxis h j) 1 : Fin (3+h) → ℝ) (softFlagEmbedding h k)
    rw [flagRealPacking_soft,Pi.single_eq_of_ne hn]
    rfl
  | inr k =>
    let k' := hardFlagIndex h k
    have he : flagAxisEquiv h (.inr k)=packedHardAxis h k' := by simp [packedHardAxis,k']
    rw [he,flagRealPacking_hard]
    by_cases hkj : k'=j
    · simp [hkj]
    · have hne := (packedHardAxis_injective h).ne hkj
      rw [Pi.single_eq_of_ne hne]
      exact Pi.single_eq_of_ne hkj _

theorem polynomial_hard_diagonal {h : ℕ} (J : MvPolynomial (Fin (3+h)) ℝ) (j : Fin (1+h)) :
    let e : Fin (1+h) → ℝ := Pi.single j 1
    fderiv ℝ (fderiv ℝ (packedFlagJet J)) 0 (0,e) (0,e)=2*J.coeff (Finsupp.single (packedHardAxis h j) 2) := by
  intro e
  let L := (flagRealPacking h).toContinuousLinearEquiv.toContinuousLinearMap
  let b := packedHardAxis h j
  let f (z : Fin (3+h) → ℝ) := eval z J
  have hc := L.iteratedFDeriv_comp_right (real_polynomial_contDiff J) 0 (i := 2) (by simp)
  have he := congrArg (fun A : RealFlagBlock h [×2]→L[ℝ] ℝ ↦ A (fun _ ↦ ((0 : Fin 2 → ℝ),e))) hc
  change iteratedFDeriv ℝ 2 (packedFlagJet J) 0 _=iteratedFDeriv ℝ 2 f (L 0) (fun _ ↦ L (0,e)) at he
  rw [map_zero,show L (0,e)=Pi.single b 1 from flagRealPacking_hard_single j] at he
  rw [iteratedFDeriv_two_apply] at he
  apply he.trans
  rw [←tensor_coordinate_partial (real_polynomial_contDiff J) 2 (fun _ ↦ b)]
  have hl : (List.ofFn (fun _ : Fin 2 ↦ b)).reverse=[b,b] := by simp [List.ofFn_succ]
  rw [hl]
  have H := mixedPartial_rational [b,b] J 1 (by simp) (J : MvPowerSeries _ ℝ) (by simp)
  simp only [map_one,div_one,←MvPowerSeries.coeff_zero_eq_constantCoeff_apply,seriesPartial_coeff,zero_add,MvPolynomial.coeff_coe] at H
  simpa [f,partialMultiplicity,partialExponent,←Finsupp.single_add] using H

theorem sampled_complement_hard_metric {h d : ℕ} (hd : 4 ≤ 2*d) {a δ c B R t H J M Q V C : ℝ}
    {ha : 0 < a} {hδ : 0 < δ} {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)}
    {P : StoppingInput (3+h)} (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
    (i : Fin 2) (hC : 0 ≤ C) (hr₁ : P.r ≤ 1) (hbox : ∀ s : DerivativeSlot h,
      |projectiveTaylorBlock (by omega : 3 ≤ 2*d) p U F (derivativeSlotEmbedding (by omega) s)| ≤ C*jetWidth P.r a (slotKind s)) :
    let e := softFlagEmbedding h
    let j := middleHardIndex h
    let b := packedHardAxis h j
    let Y := splitSlopeJetBlocks hd e (projectiveTaylorBlock le_rfl p U F)
    let Z := splitMixedPair hd e i b (packedHardAxis_outside j) Y.2.2
    let J₀ := mixedComplementPolynomial hd e i b (packedHardAxis_outside j) Z.2
    let g := packedFlagJet J₀
    (∀ z : Fin (1+h) → ℝ, z ≠ 0 → 0 < fderiv ℝ (fderiv ℝ g) 0 (0,z) (0,z)) ∧
      fderiv ℝ (fderiv ℝ g) 0 (0,Pi.single j 1) (0,Pi.single j 1) ≤ 2*C*a^2 := by
  intro e j b Y Z J₀ g
  let Q₀ := softFlagPolynomial (fun s ↦ Y.1 s) Y.2.1
  let K := (fullProjectiveJet p U F).val
  have he : K=mixedSlicePolynomial e i b J₀ Q₀ (Z.1 0) (Z.1 1) := sampled_jet_polynomial_split hd p U F e i b _
  have hx (z : Fin (1+h) → ℝ) : fderiv ℝ (fderiv ℝ (packedFlagJet K)) 0 (0,z) (0,z)=
      fderiv ℝ (fderiv ℝ g) 0 (0,z) (0,z) := by
    rw [he,packed_mixed_slice]
    exact (mixed_slot_hard_rows (packedFlagJet_contDiff J₀) (real_polynomial_contDiff Q₀) i j (Z.1 0) (Z.1 1) (0,z) z).1
  constructor
  · intro z hz
    rw [←hx]
    exact sampled_raw_hard_positive (by omega) S z hz
  · rw [←hx,polynomial_hard_diagonal]
    have h := (sampled_fifth_flag_widths hd p U F hC P.threshold_pos.le hr₁ hbox i).2.2.2
    change |K.coeff (Finsupp.single b 2)| ≤ C*a^2 at h
    linarith only [(le_abs_self _).trans h]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
