import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FlagJetProbability
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TiltModulus

/-! Slicing of the full fixed-frame projective jet by two slope coordinates.
The frozen complement may select a different continuous planar objective and
slope disk on each slice. -/

noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal Pointwise
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def splitTiltJet {I J : Type*} [Fintype I] [Fintype J] (e : Fin 2 ⊕ J ≃ I) :
    (I → ℝ) ≃ᵐ TiltPlane × (J → ℝ) :=
  ((MeasurableEquiv.piCongrLeft (fun _ : I ↦ ℝ) e).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ J ↦ ℝ))).trans
      ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).prodCongr (MeasurableEquiv.refl _))

theorem splitTiltJet_preserving {I J : Type*} [Fintype I] [Fintype J] (e : Fin 2 ⊕ J ≃ I) :
    MeasurePreserving (splitTiltJet e) volume volume :=
  ((PiLp.volume_preserving_toLp (Fin 2)).prod (MeasurePreserving.id (volume : Measure (J → ℝ)))).comp
    ((volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin 2 ⊕ J ↦ ℝ)).comp
      (volume_measurePreserving_piCongrLeft (fun _ : I ↦ ℝ) e).symm)

theorem projective_tilt_windows {n d : ℕ} (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Fin n → ℝ) (U : ChartFrame n), ‖frameParameters x U‖ ≤ B →
      ∀ (J : Type) [Fintype J] (e : Fin 2 ⊕ J ≃ PoleJetIndex n (2*d) (2*d))
        (Q : Set (J → ℝ)), MeasurableSet Q → ∀ (E : Set (TiltPlane × (J → ℝ))), MeasurableSet E →
        (∀ z ∈ E, z.2 ∈ Q) → ∀ {D b ρ curv : ℝ}, 0 ≤ b → 0 ≤ ρ → 0 < curv → curv ≤ 1 →
        ∀ {K : Set TiltPlane}, IsCompact K → K.Nonempty → (∀ v ∈ K, ‖v‖ ≤ D) →
        (∀ y ∈ Q, ∃ (P : TiltPlane → ℝ) (a₀ : TiltPlane), ContinuousOn P K ∧
          ∀ a, (a,y) ∈ E → ∃ t ∈ closedBall a₀ b, a=ρ • t ∧ ¬ HasQuadraticGrowth P K curv t) →
        law (n+1) (2*d) ((fun G ↦ splitTiltJet e (projectiveTaylorBlock le_rfl x U G)) ⁻¹' E)
          ≤ ENNReal.ofReal C * (ENNReal.ofReal (ρ^2*(4*Real.pi*D*curv*b))*volume Q) := by
  obtain ⟨C,hC,H⟩ := uniform_projectiveTaylorBlock_volume (n := n) (d := d) le_rfl B
  refine ⟨C,hC,?_⟩
  intro x U hx J inst e Q hQ E hE hbox D b ρ curv hb hρ hcurv hcurv' K hK hne hD hslice
  let A := 4*Real.pi*D*curv*b
  have hD₀ : 0 ≤ D := let ⟨v,hv⟩ := hne; (norm_nonneg _).trans (hD v hv)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hsec (y : J → ℝ) : volume ((fun a ↦ (a,y)) ⁻¹' E) ≤
      Q.indicator (fun _ ↦ ENNReal.ofReal (ρ^2*A)) y := by
    by_cases hy : y ∈ Q
    · rw [indicator_of_mem hy]
      obtain ⟨P,a₀,hP,h⟩ := hslice y hy
      let S := {t ∈ closedBall a₀ b | tiltModulus P K t < curv}
      have hsub : ((fun a ↦ (a,y)) ⁻¹' E) ⊆ ρ • S := by
        intro a ha
        obtain ⟨t,ht,rfl,ht'⟩ := h a ha
        exact ⟨t,⟨ht,lt_of_not_ge (fun hh ↦ ht' ((le_tiltModulus_iff hK hne hP ⟨hcurv.le,hcurv'⟩ t).mp hh))⟩,rfl⟩
      have hfin : volume S ≠ ⊤ := measure_ne_top_of_subset (fun t ht ↦ ht.1) (isCompact_closedBall a₀ b).measure_ne_top
      have harea : volume S ≤ ENNReal.ofReal A := by
        rw [← ofReal_measureReal hfin]
        exact ENNReal.ofReal_le_ofReal (area_tiltModulus_lt hK hne hP hb hcurv hcurv' hD a₀)
      apply (measure_mono hsub).trans
      rw [Measure.addHaar_smul_of_nonneg volume hρ,ENNReal.ofReal_mul (sq_nonneg _)]
      simpa [TiltPlane] using mul_le_mul_of_nonneg_left harea (bot_le : 0 ≤ ENNReal.ofReal (ρ^2))
    · rw [indicator_of_notMem hy]
      have h : (fun a ↦ (a,y)) ⁻¹' E = ∅ := eq_empty_iff_forall_notMem.mpr (fun _ ha ↦ hy (hbox _ ha))
      simp [h]
  have hvol : volume E ≤ ENNReal.ofReal (ρ^2*A) * volume Q := by
    change (volume.prod volume) E ≤ _
    rw [Measure.prod_apply_symm hE]
    apply (lintegral_mono hsec).trans_eq
    rw [lintegral_indicator hQ,setLIntegral_const]
  apply (H x U hx _ ((splitTiltJet e).measurable hE)).trans
  rw [(splitTiltJet_preserving e).measure_preimage hE.nullMeasurableSet]
  exact mul_le_mul_of_nonneg_left hvol bot_le

theorem volume_rectangularBox {I : Type*} [Fintype I] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    volume (rectangularBox w) = ENNReal.ofReal (∏ i, 2*w i) := by
  rw [←rectangularBox_volume w hw]
  exact (ofReal_measureReal (by exact measure_Icc_lt_top.ne)).symm

theorem projective_tilt_slices {n d : ℕ} (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Fin n → ℝ) (U : ChartFrame n), ‖frameParameters x U‖ ≤ B →
      ∀ (J : Type) [Fintype J] (e : Fin 2 ⊕ J ≃ PoleJetIndex n (2*d) (2*d))
        (w : J → ℝ), (∀ j, 0 ≤ w j) → ∀ (E : Set (TiltPlane × (J → ℝ))), MeasurableSet E →
        (∀ z ∈ E, z.2 ∈ rectangularBox w) → ∀ {D b ρ curv : ℝ}, 0 ≤ b → 0 ≤ ρ → 0 < curv → curv ≤ 1 →
        ∀ {K : Set TiltPlane}, IsCompact K → K.Nonempty → (∀ v ∈ K, ‖v‖ ≤ D) →
        (∀ y ∈ rectangularBox w, ∃ (P : TiltPlane → ℝ) (a₀ : TiltPlane), ContinuousOn P K ∧
          ∀ a, (a,y) ∈ E → ∃ t ∈ closedBall a₀ b, a=ρ • t ∧ ¬ HasQuadraticGrowth P K curv t) →
        law (n+1) (2*d) ((fun G ↦ splitTiltJet e (projectiveTaylorBlock le_rfl x U G)) ⁻¹' E)
          ≤ ENNReal.ofReal (C * ((∏ j, 2*w j) * ρ^2 * (4*Real.pi*D*curv*b))) := by
  obtain ⟨C,hC,H⟩ := projective_tilt_windows (n := n) (d := d) B
  refine ⟨C,hC,?_⟩
  intro x U hx J inst e w hw E hE hbox D b ρ curv hb hρ hcurv hcurv' K hK hne hD hslice
  apply (H x U hx J e (rectangularBox w) measurableSet_Icc E hE hbox hb hρ hcurv hcurv' hK hne hD hslice).trans_eq
  have hD₀ : 0 ≤ D := let ⟨v,hv⟩ := hne; (norm_nonneg _).trans (hD v hv)
  rw [volume_rectangularBox w hw,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul hC.le]
  congr 1
  ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
