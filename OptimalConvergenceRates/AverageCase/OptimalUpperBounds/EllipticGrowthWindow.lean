import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalMicroGrowthEvent
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledRealWindowHeight

/-! # Gaussian estimate for the Taylor coefficients in a moving elliptic frame

The nonlinear window is measured on the fine Taylor expansion of the sampled objective.
The exceptional area of its slopes is conditional on all twelve nonlinear coefficients
and the physical remainder. -/

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private def fineRows (ℓ : ℝ) (q : Fin 12 → ℝ) : Fin 12 → ℝ :=
  binaryOutputEquiv.symm (microTaylorBlocks ℓ (binaryOutputEquiv q))

private theorem measurable_fineRows (ℓ : ℝ) : Measurable (fineRows ℓ) :=
  binaryOutputEquiv.symm.measurable.comp ((microTaylorBlocks_measurable ℓ).comp
    binaryOutputEquiv.measurable)

private theorem fineRows_volume {ℓ : ℝ} (hℓ : 0 < ℓ) {B : Set (Fin 12 → ℝ)}
    (hB : MeasurableSet B) :
    volume (fineRows ℓ ⁻¹' B) = ENNReal.ofReal (ℓ^10) * volume B := by
  let W := binaryOutputEquiv.symm ⁻¹' B
  have hW : MeasurableSet W := hB.preimage binaryOutputEquiv.symm.measurable
  change volume (binaryOutputEquiv ⁻¹' (microTaylorBlocks ℓ ⁻¹' W)) = _
  rw [binaryOutputEquiv_preserving.measure_preimage
    ((hW.preimage (microTaylorBlocks_measurable ℓ)).nullMeasurableSet),
    ← Measure.map_apply (microTaylorBlocks_measurable ℓ) hW, microTaylorBlocks_map hℓ,
    Measure.smul_apply, smul_eq_mul, binaryOutputEquiv_preserving.symm.measure_preimage hB.nullMeasurableSet]

set_option maxHeartbeats 650000 in
/-- At one center, the true sampled coefficients satisfy the exceptional slope estimate
times the physical remainder volume and the Lebesgue volume of any fine nonlinear window.
The sampling parameters may enter the physical remainder window measurably. -/
theorem moving_fine_growth_window (h d : ℕ) (hd : 4 ≤ 2*d) {δ c R t H J M X : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (ht : 0 < t) (hH : 0 < H) (hJ : 0 ≤ J)
    (hM : 0 ≤ M) (hX : 0 ≤ X) (Z V : ℝ) :
    ∃ η D : ℝ, 0 < η ∧ 0 < D ∧
    ∀ {l r j A ℓ Y b κ : ℝ}, 0 < l → 2*l ≤ 1 → (hr : 0 < r) → r ≤ 1/2 →
      (hj : 0 < j) → 0 < A → 0 < ℓ → 0 ≤ Y → 0 ≤ b → 0 < κ → κ ≤ 1 →
    ∀ e : ℝ, r/l ≤ η → r/(l*j)*(1+j+|e|)*(X+5) ≤ η →
    ∀ x : Fin 2 → ℝ, ‖x‖+ℓ*Y ≤ X →
    ∀ {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ) [SFinite ν] {T : Set Θ}, MeasurableSet T →
    ∀ p : Θ → AffineParameters (3+h), Measurable p →
    (∀ θ ∈ T, ∃ U : ChartFrame (3+h), p θ = (frameParameters (p θ).1 U).1 ∧ ‖frameParameters (p θ).1 U‖ ≤ Z) →
    ∀ W : Set (Θ × (slopeJetRemainder hd (softFlagEmbedding h) → ℝ)), MeasurableSet W →
    ∀ C : ℝ, (∀ θ ∈ T, volume ((fun z ↦ (θ,z)) ⁻¹' W) ≤ ENNReal.ofReal C) →
    ∀ B₀ : Set (Fin 12 → ℝ), MeasurableSet B₀ →
    ∃ E : Set (Form ((3+h)+1) (2*d) × Θ), MeasurableSet E ∧
      (law ((3+h)+1) (2*d)).prod ν E ≤ ν T *
        (signedJointDensity D δ r j A ℓ * ENNReal.ofReal (8*Real.pi*Y*κ*b) *
          (ENNReal.ofReal C * (ENNReal.ofReal (ℓ^10) * volume B₀))) ∧
      ∀ θ ∈ T, ∀ U : ChartFrame (3+h), p θ = (frameParameters (p θ).1 U).1 → ‖frameParameters (p θ).1 U‖ ≤ Z →
      ∀ {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)} {a B Q : ℝ} {ha : 0 < a}
        (S : SampledPlanarResidual F (p θ).1 U P a δ ha hδ c B R t H J M Q V),
        P.r=r → l ≤ a → a ≤ 2*l → (θ,(slopeNonlinearBlocks hd (p θ).1 U F).2) ∈ W →
        let f := microProfile (realChartValue (S.signedProfile hr hj A e)) x ℓ
        (fun i ↦ binaryTaylorRow i f 0) ∈ B₀ →
        ‖WithLp.toLp 2 (S.signedWellObservation hd hj A e ℓ x 0).2‖ ≤ b →
        ¬HasQuadraticGrowth (fun y ↦ f (WithLp.ofLp y)) (tiltSamplingDisk Y) κ 0 → (F,θ) ∈ E := by
  classical
  obtain ⟨η,D,hη,hD,Hphys⟩ := physical_micro_growth_event h d hd (c := c) hδ hR ht hH hJ hM hX Z V
  refine ⟨min η (t/2),D,lt_min hη (by positivity),hD,?_⟩
  intro l r j A ℓ Y b κ hl hl₁ hr hr₁ hj hA hℓ hY hb hκ hκ₁ e hσ hsc x hx
    Θ _ ν _ T hT p hp hframe W hW C hvol B₀ hB₀
  obtain ⟨E₀,obs,hE₀,ho,Hobs⟩ := Hphys hl hl₁ hr hr₁ hj hA hℓ hY hb hκ hκ₁ e
    (hσ.trans (min_le_left ..)) (hsc.trans (min_le_left ..)) x hx
  let args (z : Form ((3+h)+1) (2*d) × Θ) := (z.1,p z.2)
  have hargs : Measurable args := measurable_fst.prodMk (hp.comp measurable_snd)
  let N := fineRows ℓ ⁻¹' B₀
  have hN : MeasurableSet N := hB₀.preimage (measurable_fineRows ℓ)
  let E := {z | z.2 ∈ T ∧ args z ∈ E₀ ∧ (z.2,(obs (args z)).1.1) ∈ W ∧ (obs (args z)).1.2 ∈ N}
  have hu := measurable_fst.comp (ho.comp hargs)
  have hE : MeasurableSet E := (hT.preimage measurable_snd).inter
    ((hE₀.preimage hargs).inter ((hW.preimage (measurable_snd.prodMk (measurable_fst.comp hu))).inter
      (hN.preimage (measurable_snd.comp hu))))
  let μ := law ((3+h)+1) (2*d)
  let cap := signedJointDensity D δ r j A ℓ * ENNReal.ofReal (8*Real.pi*Y*κ*b) *
    (ENNReal.ofReal C * (ENNReal.ofReal (ℓ^10) * volume B₀))
  refine ⟨E,hE,?_,?_⟩
  · rw [Measure.prod_apply_symm hE]
    calc _ ≤ ∫⁻ θ, T.indicator (fun _ ↦ cap) θ ∂ν := by
            apply lintegral_mono
            intro θ
            by_cases hθ : θ ∈ T
            · rw [indicator_of_mem hθ]
              obtain ⟨U,hpU,hZ⟩ := hframe θ hθ
              let frame (F : Form ((3+h)+1) (2*d)) := (F,(frameParameters (p θ).1 U).1)
              let win := ((fun v ↦ (θ,v)) ⁻¹' W) ×ˢ N
              have heq : (fun F ↦ (F,θ)) ⁻¹' E = frame ⁻¹' E₀ ∩
                  (fun F ↦ (obs (frame F)).1) ⁻¹' win := by
                ext F
                change (θ ∈ T ∧ _ ∧ _ ∧ _) ↔ _
                rw [and_iff_right hθ,show args (F,θ) = frame F from congrArg (Prod.mk F) hpU]
                rfl
              change μ ((fun F ↦ (F,θ)) ⁻¹' E) ≤ cap
              rw [heq]
              apply ((Hobs (p θ).1 U hZ).2 win
                ((hW.preimage (measurable_prodMk_left (x := θ))).prod hN)).trans
              apply mul_le_mul_of_nonneg_left _ bot_le
              change volume (((fun v ↦ (θ,v)) ⁻¹' W) ×ˢ N) ≤ _
              rw [Measure.volume_eq_prod,Measure.prod_prod,show volume N = _ from fineRows_volume hℓ hB₀]
              exact mul_le_mul_of_nonneg_right (hvol θ hθ) bot_le
            · rw [indicator_of_notMem hθ]
              have he : (fun F ↦ (F,θ)) ⁻¹' E = ∅ :=
                eq_empty_iff_forall_notMem.mpr fun _ hz ↦ hθ hz.1
              simp only [he,measure_empty,le_refl]
         _ = _ := (lintegral_indicator_const hT _).trans (mul_comm ..)
  · intro θ hθ U hpU hZ F P a B Q ha S hPr hla hal hwin f hrow hslope hfail
    have hdom : P.r/(a*j)*(1+j+|e|)*‖x+ℓ • 0‖ < t := by
      rw [hPr,smul_zero,add_zero]
      calc _ ≤ r/(l*j)*(1+j+|e|)*(X+5) := by
             have hxl : ‖x‖ ≤ X+5 := by linarith only [hx,mul_nonneg hℓ.le hY]
             gcongr
           _ ≤ t/2 := hsc.trans (min_le_right ..)
           _ < t := half_lt_self ht
    let v := S.signedWellObservation hd hj A e ℓ x 0
    obtain ⟨hob,hbad⟩ := (Hobs (p θ).1 U hZ).1 S hPr hla hal
    subst r
    have hh := S.signedWellObservation_output hd hj A e hℓ x 0 hdom
    let rows (z : MixedWellOutput h hd) : BinaryJetBlocks :=
      (z.2.2.1.2.2.1,z.2.2.1.2.1,z.2.1)
    have hrows := congrArg rows hh
    change microTaylorBlocks ℓ (binaryOutputEquiv v.1.2) =
      binaryOutputEquiv (fun i ↦ binaryTaylorRow i f 0) at hrows
    have hv : fineRows ℓ v.1.2 = fun i ↦ binaryTaylorRow i f 0 := by
      unfold fineRows
      rw [hrows,MeasurableEquiv.symm_apply_apply]
    have he : args (F,θ) = (F,(frameParameters (p θ).1 U).1) := congrArg (Prod.mk F) hpU
    refine ⟨hθ,?_,?_,?_⟩ <;> rw [he]
    · exact hbad hslope hfail
    · rwa [hob]
    · rw [hob]
      change fineRows ℓ v.1.2 ∈ B₀
      rwa [hv]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
