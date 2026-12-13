import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedMicroGrowthProbability
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RawSignedHeightMean

/-! Gaussian comparison for a measurable set of forms carrying sampled
growth obstructions and a common window for the remaining nonlinear data. -/

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem sampled_micro_growth_probability (h d : ℕ) (hd : 4 ≤ 2*d) {c B R t H J M Q V δ X : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (ht : 0 < t) (hH : 0 < H) (hJ : 0 ≤ J)
    (hM : 0 ≤ M) (hX : 0 ≤ X) (Z : ℝ) :
    ∃ η D : ℝ, 0 < η ∧ 0 < D ∧
      ∀ {l r j A L Y b κ : ℝ}, 0 < l → (hr : 0 < r) → (hj : 0 < j) → 0 < A → 0 < L →
      0 ≤ Y → 0 ≤ b → 0 < κ → κ ≤ 1 → ∀ e : ℝ, r/l ≤ η → r/(l*j)*(1+j+|e|)*(X+5) ≤ η →
      ∀ (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h)), ‖frameParameters p U‖ ≤ Z →
      ∀ x : Fin 2 → ℝ, ‖x‖+L*Y ≤ X →
      ∀ (E : Set (Form ((3+h)+1) (2*d))) (W : Set ((slopeJetRemainder hd (softFlagEmbedding h) → ℝ) × (Fin 12 → ℝ))),
      MeasurableSet E → MeasurableSet W →
      (∀ F ∈ E, ∃ (P : StoppingInput (3+h)) (a : ℝ) (ha : 0 < a)
        (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V),
        P.r=r ∧ l ≤ a ∧ a ≤ 2*l ∧ a ≤ 1 ∧
        let v := S.signedWellObservation hd hj A e L x 0
        v.1 ∈ W ∧ ‖WithLp.toLp 2 v.2‖ ≤ b ∧
        ¬HasQuadraticGrowth (fun y ↦ microProfile (realChartValue (S.signedProfile hr hj A e)) x L (WithLp.ofLp y))
          (tiltSamplingDisk Y) κ 0) →
      law ((3+h)+1) (2*d) E ≤ signedJointDensity D δ r j A L * ENNReal.ofReal (8*Real.pi*Y*κ*b) * volume W := by
  obtain ⟨η,D,hη,hD,Hprob⟩ :=
    signed_micro_growth_probability (c := c) (B := B) (Q := Q) (V := V) h d hd hδ hR ht hH hJ hM hX Z
  refine ⟨η,D,hη,hD,?_⟩
  intro l r j A L Y b κ hl hr hj hA hL hY hb hκ hκ₁ e hσ hscale p U hp x hx E W hE hW hsample
  let i := slopeIndexEquiv (by omega : 1 ≤ 2*d) (softFlagEmbedding h)
  let coord := fullTaylorCoordinates (d := d) p U
  let split := splitTiltJet i
  let inv z := coord.symm (split.symm z)
  have hi : Measurable inv := coord.symm.toLinearMap.continuous_of_finiteDimensional.measurable.comp split.symm.measurable
  have hleft (F) : inv (split (projectiveTaylorBlock le_rfl p U F)) = F := by
    rw [← fullTaylorCoordinates_apply]
    exact (congrArg coord.symm (split.symm_apply_apply _)).trans (coord.symm_apply_apply _)
  have hright (z) : split (projectiveTaylorBlock le_rfl p U (inv z)) = z := by
    rw [← fullTaylorCoordinates_apply]
    exact (congrArg split (coord.apply_symm_apply _)).trans (split.apply_symm_apply _)
  have hpre : (fun F ↦ split (projectiveTaylorBlock le_rfl p U F)) ⁻¹' (inv ⁻¹' E) = E := by
    ext F
    change inv (split (projectiveTaylorBlock le_rfl p U F)) ∈ E ↔ _
    rw [hleft]
  rw [← hpre]
  apply Hprob hl hr hj hA hL hY hb hκ hκ₁ e hσ hscale p U hp x x
    ((le_add_of_nonneg_right (mul_nonneg hL.le hY)).trans hx) hx _ W (hi hE) hW
  · intro z hz
    obtain ⟨P,a,ha,S,hPr,hla,hal,ha₁,hrow,_,_⟩ := hsample (inv z) hz
    refine ⟨_,P,a,ha,S,hright z,hPr,hla,hal,ha₁,?_⟩
    subst r
    change ((slopeNonlinearBlocks hd p U (inv z)).2,
      fun i ↦ (binaryComplexRow i (S.signedProfile P.threshold_pos hj A e) (realSlice x)).re) ∈ W
    simpa only [SampledPlanarResidual.signedWellObservation,smul_zero,add_zero] using hrow
  · intro z hz
    obtain ⟨P,a,ha,S,hPr,hla,hal,_,_,hgrad,hfail⟩ := hsample (inv z) hz
    refine ⟨_,P,a,ha,S,hright z,hPr,hla,hal,?_,hfail⟩
    subst r
    exact hgrad

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
