import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ShallowMeasuredRows

/-! The weighted slice at one fixed unit critical direction. The real
height is integrated jointly over both slopes and all three Hessian
coordinates, with the two higher Taylor rows held fixed. -/

noncomputable section

open Set Metric MeasureTheory Matrix Finset
open scoped ENNReal
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def unitSlopeMatrix (u : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![u 0,u 1;-u 1,u 0]

theorem unitSlopeMatrix_apply (u g : Fin 2 → ℝ) :
    (unitSlopeMatrix u).mulVec g= ![vertexDot u g,vertexDot (vertexNormal u) g] := by
  ext i; fin_cases i <;> simp [unitSlopeMatrix,mulVec,dotProduct,Fin.sum_univ_two,vertexDot,vertexNormal]

def unitSlopeWindow (u : Fin 2 → ℝ) (a b : ℝ) :=
  (unitSlopeMatrix u).mulVec ⁻¹' rectangularBox ![a,b]

theorem unitSlopeWindow_mem {u g : Fin 2 → ℝ} {a b : ℝ} (h₁ : |vertexDot u g| ≤ a)
    (h₂ : |vertexDot (vertexNormal u) g| ≤ b) : g ∈ unitSlopeWindow u a b := by
  change (unitSlopeMatrix u).mulVec g ∈ rectangularBox ![a,b]
  rw [unitSlopeMatrix_apply]
  constructor <;> intro i <;> fin_cases i
  · exact (abs_le.mp h₁).1
  · exact (abs_le.mp h₂).1
  · exact (abs_le.mp h₁).2
  · exact (abs_le.mp h₂).2

theorem unitSlopeWindow_volume {u : Fin 2 → ℝ} (hu : u 0^2+u 1^2=1) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    volume (unitSlopeWindow u a b)=ENNReal.ofReal (4*a*b) := by
  let L := (unitSlopeMatrix u).toLin'
  have hdet : L.det=1 := by rw [LinearMap.det_toLin',det_fin_two]; change u 0*u 0-u 1*(-u 1)=1; linarith only [hu]
  change volume (L ⁻¹' rectangularBox ![a,b])=_
  rw [Measure.addHaar_preimage_linearMap volume (show L.det ≠ 0 from hdet ▸ one_ne_zero),hdet,inv_one,abs_one,ENNReal.ofReal_one,one_mul]
  have hw (i : Fin 2) : 0 ≤ (![a,b] : Fin 2 → ℝ) i := by fin_cases i <;> assumption
  rw [← ofReal_measureReal (by exact measure_Icc_lt_top.ne),rectangularBox_volume _ hw]
  congr 1
  simp only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
  ring

theorem transverse_output_shape_continuous (u : Fin 2 → ℝ) (q : Fin 5 → ℝ) :
    Continuous (fun c ↦ transverseOutputShape u c q) := by
  let n := vertexNormal u
  let L := (binaryFormChange 3 (n 0) (u 0) (n 1) (u 1)).toLin'
  have hl := L.continuous_of_finiteDimensional
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun c : Fin 4 → ℝ ↦ L c 0)
    exact (continuous_apply 0).comp hl
  · change Continuous (fun c : Fin 4 → ℝ ↦ L c 1)
    exact (continuous_apply 1).comp hl
  all_goals exact continuous_const

abbrev RealWellSlice := (Fin 2 → ℝ) × (Fin 4 → ℝ) × (Fin 3 → ℝ) × (Fin 2 → ℝ)

def realWellSliceSet (Z : Set (Fin 2 → ℝ)) (C : Set (Fin 4 → ℝ)) (u : Fin 2 → ℝ)
    (M a b l m : ℝ) : Set RealWellSlice :=
  Z ×ˢ C ×ˢ ((transverseOutputQuadratic u) ⁻¹' transverseHessianWindow M a b) ×ˢ unitSlopeWindow u l m

def realWellSliceWeight (Z : Set (Fin 2 → ℝ)) (C : Set (Fin 4 → ℝ)) (u : Fin 2 → ℝ) (q : Fin 5 → ℝ)
    (M a b l m R K τ : ℝ) : RealWellSlice → ℝ≥0∞ :=
  (realWellSliceSet Z C u M a b l m).indicator (fun z ↦ ENNReal.ofReal (transverseReciprocalHeight K τ
    (vertexTransverseOffset R (transverseOutputShape u z.2.1 q)) (transverseOutputQuadratic u z.2.2.1 0)))

theorem real_well_slice_measurable {Z : Set (Fin 2 → ℝ)} {C : Set (Fin 4 → ℝ)} (hZ : MeasurableSet Z)
    (hC : MeasurableSet C) (u : Fin 2 → ℝ) (q : Fin 5 → ℝ) (M a b l m R K τ : ℝ) :
    MeasurableSet (realWellSliceSet Z C u M a b l m) ∧ Measurable (realWellSliceWeight Z C u q M a b l m R K τ) := by
  let n := vertexNormal u
  let L := (binaryFormChange 2 (n 0) (u 0) (n 1) (u 1)).toLin'
  have hw : MeasurableSet (transverseHessianWindow M a b) := ((measurableSet_Icc.prod measurableSet_Icc).preimage
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).measurable)
  have he : MeasurableSet (realWellSliceSet Z C u M a b l m) := hZ.prod (hC.prod ((hw.preimage L.continuous_of_finiteDimensional.measurable).prod
    (measurableSet_Icc.preimage (unitSlopeMatrix u).toLin'.continuous_of_finiteDimensional.measurable)))
  refine ⟨he,Measurable.indicator ?_ he⟩
  apply ENNReal.measurable_ofReal.comp
  apply Measurable.div measurable_const
  apply Measurable.max measurable_const
  apply continuous_abs.measurable.comp
  apply Measurable.add
  · exact (measurable_pi_apply 0).comp (L.continuous_of_finiteDimensional.measurable.comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  · exact (vertex_transverse_offset_continuous R).measurable.comp ((transverse_output_shape_continuous u q).measurable.comp
      (measurable_fst.comp measurable_snd))

private theorem unit_hessian_slice {u : Fin 2 → ℝ} (hu : u 0^2+u 1^2=1)
    {M a b K τ : ℝ} (hM : 0 ≤ M) (ha : 0 ≤ a) (hb : 0 ≤ b) (hK : 0 ≤ K)
    (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (s : ℝ) :
    (∫⁻ j in (transverseOutputQuadratic u) ⁻¹' transverseHessianWindow M a b,
      ENNReal.ofReal (transverseReciprocalHeight K τ s (transverseOutputQuadratic u j 0))) ≤
       ENNReal.ofReal (4*a*b*(K*τ^3)*(2*M+2*Real.log τ⁻¹)) := by
  let n := vertexNormal u
  let L := (binaryFormChange 2 (n 0) (u 0) (n 1) (u 1)).toLin'
  let H : Set (Fin 3 → ℝ) := L ⁻¹' transverseHessianWindow M a b
  let G (j : Fin 3 → ℝ) := ENNReal.ofReal (transverseReciprocalHeight K τ s (L j 0))
  have hdet : n 0*u 1-u 0*n 1= -1 := by change (-u 1)*u 1-u 0*u 0= -1; linarith only [hu]
  have hH : MeasurableSet H := (((measurableSet_Icc.prod measurableSet_Icc).preimage
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).measurable).preimage L.continuous_of_finiteDimensional.measurable)
  have hh := transverse_quadratic_height_mean (x := n 0) (y := u 0) (u := n 1) (v := u 1) (s := s)
    (hdet ▸ (by norm_num : (-1:ℝ) ≠ 0)) hM ha hb hK hτ hτ₁ (H.indicator G) (by
      intro j hj
      have hmem : j ∈ H := by by_contra hh; exact hj (indicator_of_notMem hh _)
      obtain ⟨h₀,h₁,h₂⟩ := (transverse_hessian_window_iff M a b (L j)).mp hmem
      exact ⟨h₀,h₁,h₂,(indicator_of_mem hmem _).le⟩)
  rw [lintegral_indicator hH,hdet] at hh
  change (∫⁻ j in H, G j) ≤ _
  simpa only [show |(-1 : ℝ)^3|=1 by norm_num,ENNReal.ofReal_one,inv_one,one_mul] using hh

private theorem real_slice_fubini (Z : Set (Fin 2 → ℝ)) (C : Set (Fin 4 → ℝ))
    (H : Set (Fin 3 → ℝ)) (S : Set (Fin 2 → ℝ)) (G : (Fin 4 → ℝ) → (Fin 3 → ℝ) → ℝ≥0∞)
    (hGG : Measurable (fun z : RealWellSlice ↦ G z.2.1 z.2.2.1))
    (hG : ∀ c, Measurable (G c)) {V w : ℝ≥0∞} (hs : volume S=w) (hw : w ≠ ⊤)
    (hj : ∀ c, (∫⁻ j in H, G c j) ≤ V) :
    (∫⁻ z in Z ×ˢ C ×ˢ H ×ˢ S, G z.2.1 z.2.2.1 ∂volume.prod (volume.prod (volume.prod volume))) ≤
      V*w*volume C*volume Z := by
  have slice (c : Fin 4 → ℝ) : (∫⁻ z in H ×ˢ S, G c z.1 ∂volume.prod volume) ≤ V*w := by
    rw [setLIntegral_prod (fun z : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ G c z.1) ((hG c).comp measurable_fst).aemeasurable]
    simp only [setLIntegral_const,hs]
    rw [lintegral_mul_const' _ _ hw]
    exact mul_le_mul_of_nonneg_right (hj c) bot_le
  have hC' : Measurable (fun w : (Fin 4 → ℝ) × (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ G w.1 w.2.1) :=
    hGG.comp (show Measurable (fun w : (Fin 4 → ℝ) × (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ ((0 : Fin 2 → ℝ),w)) from
      measurable_const.prodMk measurable_id)
  have inner : (∫⁻ z in C ×ˢ H ×ˢ S, G z.1 z.2.1 ∂volume.prod (volume.prod volume)) ≤ V*w*volume C := by
    rw [setLIntegral_prod (fun z : (Fin 4 → ℝ) × (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ G z.1 z.2.1) hC'.aemeasurable]
    exact (lintegral_mono (μ := volume.restrict C) (f := fun c ↦ ∫⁻ z in H ×ˢ S, G c z.1 ∂volume.prod volume)
      (g := fun _ ↦ V*w) slice).trans_eq (setLIntegral_const ..)
  rw [setLIntegral_prod (fun z : RealWellSlice ↦ G z.2.1 z.2.2.1) hGG.aemeasurable]
  change (∫⁻ _x in Z, (∫⁻ y in C ×ˢ H ×ˢ S, G y.1 y.2.1 ∂volume.prod (volume.prod volume))) ≤ _
  rw [setLIntegral_const]
  exact mul_le_mul_of_nonneg_right inner bot_le

theorem real_well_slice_mean {Z : Set (Fin 2 → ℝ)} {C : Set (Fin 4 → ℝ)} (hZ : MeasurableSet Z)
    (hC : MeasurableSet C) {u : Fin 2 → ℝ} (hu : u 0^2+u 1^2=1) (q : Fin 5 → ℝ)
    {M a b l m R K τ : ℝ} (hM : 0 ≤ M) (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ l) (hm : 0 ≤ m)
    (hK : 0 ≤ K) (hτ : 0 < τ) (hτ₁ : τ ≤ 1) :
    (∫⁻ z, realWellSliceWeight Z C u q M a b l m R K τ z) ≤
      ENNReal.ofReal (4*a*b*(K*τ^3)*(2*M+2*Real.log τ⁻¹))*ENNReal.ofReal (4*l*m)*volume C*volume Z := by
  let n := vertexNormal u
  let L := (binaryFormChange 2 (n 0) (u 0) (n 1) (u 1)).toLin'
  let H : Set (Fin 3 → ℝ) := L ⁻¹' transverseHessianWindow M a b
  let S := unitSlopeWindow u l m
  let G (c : Fin 4 → ℝ) (j : Fin 3 → ℝ) := ENNReal.ofReal (transverseReciprocalHeight K τ
    (vertexTransverseOffset R (transverseOutputShape u c q)) (L j 0))
  let V := ENNReal.ofReal (4*a*b*(K*τ^3)*(2*M+2*Real.log τ⁻¹))
  let w := ENNReal.ofReal (4*l*m)
  have hG (c : Fin 4 → ℝ) : Measurable (G c) := ENNReal.measurable_ofReal.comp
    ((transverse_reciprocal_continuous K _ hτ).measurable.comp ((measurable_pi_apply 0).comp L.continuous_of_finiteDimensional.measurable))
  have hs : volume S=w := unitSlopeWindow_volume hu hl hm
  have he := (real_well_slice_measurable hZ hC u q M a b l m R K τ).1
  rw [realWellSliceWeight,lintegral_indicator he]
  change (∫⁻ z in Z ×ˢ C ×ˢ H ×ˢ S, G z.2.1 z.2.2.1 ∂volume.prod (volume.prod (volume.prod volume))) ≤ _
  have hGG : Measurable (fun z : RealWellSlice ↦ G z.2.1 z.2.2.1) := by
    apply ENNReal.measurable_ofReal.comp
    apply Measurable.div measurable_const
    apply Measurable.max measurable_const
    apply continuous_abs.measurable.comp
    exact ((measurable_pi_apply 0).comp (L.continuous_of_finiteDimensional.measurable.comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))).add
        ((vertex_transverse_offset_continuous R).measurable.comp ((transverse_output_shape_continuous u q).measurable.comp
          (measurable_fst.comp measurable_snd)))
  exact real_slice_fubini Z C H S G hGG hG hs ENNReal.ofReal_ne_top
    (fun c ↦ unit_hessian_slice hu hM ha hb hK hτ hτ₁ (vertexTransverseOffset R (transverseOutputShape u c q)))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
