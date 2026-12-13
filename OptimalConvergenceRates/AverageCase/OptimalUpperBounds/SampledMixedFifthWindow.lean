import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledFifthConstraint
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.MiddleHardCurvature
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RawMixedFifthVolume

/-! A physical fifth observation prices two original mixed Gaussian coordinates
on a fixed stopping shell. Its window and curvature use the fixed shell radius
even when the sampled residual supplies its own stopping radius. -/

noncomputable section

open Set Metric MeasureTheory Complex
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def mixedHardAdmissible {h : ℕ} (J : MvPolynomial (Fin (3+h)) ℝ) (j : Fin (1+h)) (H l : ℝ) : Prop :=
  let g := packedFlagJet J
  let e : Fin (1+h) → ℝ := Pi.single j 1
  (∀ z : Fin (1+h) → ℝ, z ≠ 0 → 0 < fderiv ℝ (fderiv ℝ g) 0 (0,z) (0,z)) ∧
    fderiv ℝ (fderiv ℝ g) 0 (0,e) (0,e) ≤ H*l^2

theorem sampled_mixed_fifth_window (h d : ℕ) (hd : 2 ≤ d) {R t J M V U₀ Z C₀ c δ : ℝ}
    (hR : 0 < R) (ht : 0 < t) (hJ : 0 ≤ J) (hM : 0 ≤ M) (hV : 0 ≤ V) (hU : 0 ≤ U₀)
    (hZ : 0 ≤ Z) (hC₀ : 0 ≤ C₀) (hδ : 0 < δ) :
    ∃ B₀ C : ℝ, 0 < B₀ ∧ 0 < C ∧ ∀ {l a B H Q : ℝ} {ha : 0 < a} {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)}
      {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
      (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V) (u : Fin 2 → ℝ) (i : Fin 2),
      ‖F‖ ≤ Z → ‖frameParameters p U‖ ≤ Z → ‖u‖ ≤ U₀ → 0 < l → l ≤ a → a ≤ 2*l → a ≤ 1 →
      let σ := P.r/a
      σ ≤ 1 → σ ≤ t/4 → J*σ^2 ≤ min R (t/8)/4 →
      (∀ s : DerivativeSlot h, |projectiveTaylorBlock (by omega : 3 ≤ 2*d) p U F (derivativeSlotEmbedding (by omega) s)| ≤
        C₀*jetWidth P.r a (slotKind s)) →
      let e := softFlagEmbedding h
      let j := middleHardIndex h
      let b := packedHardAxis h j
      let hd' : 4 ≤ 2*d := by omega
      let Y := splitSlopeJetBlocks hd' e (projectiveTaylorBlock le_rfl p U F)
      let Z' := splitMixedPair hd' e i b (packedHardAxis_outside j) Y.2.2
      let J₀ := mixedComplementPolynomial hd' e i b (packedHardAxis_outside j) Z'.2
      let W := |unitWellCoeff (realChartValue S.b) 0 u 0 5|+a*|unitWellCoeff (realChartValue S.b) 0 u 0 4|+σ^2+a*P.r
      mixedHardAdmissible J₀ j (1+8*C₀) l ∧
        Z'.1 ∈ rawFifthWindow d (rationalDenominator d p U) J₀ i j u l B₀ (C*W) := by
  obtain ⟨C,hC,hf⟩ := sampled_fifth_box_constraint (c := c) h d hd hR ht hJ hM hV hU hZ hC₀ hδ
  obtain ⟨K,hK,hjet⟩ := movingTaylorBlock_bounded (3+h) d (2*d) Z
  let B₀ := max (2*C₀) K
  refine ⟨B₀,C,hK.trans_le (le_max_right ..),hC,?_⟩
  intro l a B H Q ha p U F P S u i hF hp hu hl hla hal ha₁ σ hσ hσt hsep hbox e j b hd' Y Z' J₀ W
  have hr₁ := ((div_le_one ha).mp hσ).trans ha₁
  obtain ⟨hpos,hdiag⟩ := sampled_complement_hard_metric hd' S i hC₀ hr₁ hbox
  have hhard : mixedHardAdmissible J₀ j (1+8*C₀) l := by
    refine ⟨hpos,hdiag.trans ?_⟩
    calc 2*C₀*a^2 ≤ 2*C₀*(2*l)^2 := by gcongr
         _ ≤ (1+8*C₀)*l^2 := by nlinarith only [sq_nonneg l]
  refine ⟨hhard,?_,?_,?_⟩
  · have hh := (sampled_fifth_flag_widths hd' p U F hC₀ P.threshold_pos.le hr₁ hbox i).2.2.1
    calc _ ≤ C₀*a := hh
         _ ≤ C₀*(2*l) := by gcongr
         _ = l*(2*C₀) := by ring
         _ ≤ l*B₀ := by gcongr; exact le_max_left ..
  · have hh := hjet (F,(frameParameters p U).1) (max_le hF ((norm_fst_le _).trans hp))
    rw [movingTaylorBlock_eq (le_refl (2*d))] at hh
    exact ((norm_le_pi_norm (projectiveTaylorBlock le_rfl p U F) _).trans hh).trans (le_max_right ..)
  · have H := hf S u i hp hu ha₁ hσ hσt hsep hbox
    apply le_trans _ H
    rw [abs_mul,abs_mul,abs_of_pos hl,abs_of_pos ha]
    exact mul_le_mul_of_nonneg_right hla (abs_nonneg _)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
