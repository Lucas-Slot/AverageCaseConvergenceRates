import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalBlockJacobian
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.CubicHermiteCoordinates
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TrueJetBoxVolume

/-! Fubini in the true quadratic, cubic and quartic output coefficients.
The two cubic Hermite axes can depend on the complete fixed quartic.
The Hessian tests can depend on both higher blocks. -/

noncomputable section
open Set Finset Matrix MeasureTheory
open scoped ENNReal
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

abbrev BinaryJetBlocks := (Fin 3 → ℝ) × (Fin 4 → ℝ) × (Fin 5 → ℝ)

def binaryOutputEquiv : (Fin 12 → ℝ) ≃ᵐ BinaryJetBlocks :=
  (((MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) binaryBlockEquiv).symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ))).trans
      ((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ)))

theorem binaryOutputEquiv_preserving : MeasurePreserving binaryOutputEquiv volume volume :=
  ((MeasurePreserving.id (volume : Measure (Fin 3 → ℝ))).prod
    (volume_measurePreserving_sumPiEquivProdPi (fun _ ↦ ℝ))).comp
      ((volume_measurePreserving_sumPiEquivProdPi (fun _ ↦ ℝ)).comp
        (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) binaryBlockEquiv).symm)

theorem binaryOutputEquiv_values (z : Fin 12 → ℝ) :
    binaryOutputEquiv z = (fun i ↦ z (quadraticSlot i),fun i ↦ z (cubicSlot i),fun i ↦ z (quarticSlot i)) := rfl

theorem true_block_volume (E : Set BinaryJetBlocks) (hE : MeasurableSet E) :
    volume (binaryOutputEquiv ⁻¹' E) =
      ∫⁻ q : Fin 5 → ℝ, ∫⁻ c : Fin 4 → ℝ, volume ((fun u : Fin 3 → ℝ ↦ (u,c,q)) ⁻¹' E) := by
  rw [binaryOutputEquiv_preserving.measure_preimage hE.nullMeasurableSet]
  change (volume.prod (volume.prod volume)) E = _
  rw [Measure.prod_apply_symm hE,lintegral_prod_symm]
  exact (measurable_measure_prodMk_right hE).aemeasurable

theorem hermite_cubic_section (E : Set BinaryJetBlocks) (q : Fin 5 → ℝ) (x y u v : ℝ)
    (hx : x^2+y^2=1) (hu : u^2+v^2=1) (ht : x*v-y*u ≠ 0) (W : Set (Fin 4 → ℝ)) (hW : MeasurableSet W)
    (B : ℝ≥0∞) (hb : ∀ c, volume ((fun a : Fin 3 → ℝ ↦ (a,c,q)) ⁻¹' E) ≤ B)
    (hc : ∀ a c, (a,c,q) ∈ E → (cubicHermiteMatrix x y u v).mulVec c ∈ W) :
    (∫⁻ c : Fin 4 → ℝ, volume ((fun a : Fin 3 → ℝ ↦ (a,c,q)) ⁻¹' E)) ≤
      B*(ENNReal.ofReal ((x*v-y*u)^4)⁻¹*volume W) := by
  let L := (cubicHermiteMatrix x y u v).toLin'
  let D := L ⁻¹' W
  have hm : MeasurableSet D := hW.preimage L.continuous_of_finiteDimensional.measurable
  have h (c : Fin 4 → ℝ) : volume ((fun a : Fin 3 → ℝ ↦ (a,c,q)) ⁻¹' E) ≤ D.indicator (fun _ ↦ B) c := by
    by_cases hc' : c ∈ D
    · rw [indicator_of_mem hc']; exact hb c
    · rw [indicator_of_notMem hc']
      have he : (fun a : Fin 3 → ℝ ↦ (a,c,q)) ⁻¹' E = ∅ := eq_empty_iff_forall_notMem.mpr (fun a ha ↦ hc' (hc a c ha))
      rw [he,measure_empty]
  apply (lintegral_mono h).trans_eq
  rw [lintegral_indicator hm,setLIntegral_const]
  congr 1
  exact cubicHermite_volume x y u v hx hu ht W

theorem two_well_cubic_window (E : Set BinaryJetBlocks) (q : Fin 5 → ℝ) (x y u v : ℝ)
    (hx : x^2+y^2=1) (hu : u^2+v^2=1) {s : ℝ} (hs : 0 < s) (ht : s ≤ |x*v-y*u|)
    {w₁ w₂ δ : ℝ} (h₁ : 0 ≤ w₁) (h₂ : 0 ≤ w₂) (hδ : 0 ≤ δ) (B : ℝ≥0∞)
    (hb : ∀ c, volume ((fun a : Fin 3 → ℝ ↦ (a,c,q)) ⁻¹' E) ≤ B)
    (hc : ∀ a c, (a,c,q) ∈ E → (cubicHermiteMatrix x y u v).mulVec c ∈ rectangularBox ![w₁,δ,w₂,δ]) :
    (∫⁻ c : Fin 4 → ℝ, volume ((fun a : Fin 3 → ℝ ↦ (a,c,q)) ⁻¹' E)) ≤
      B*ENNReal.ofReal (16*w₁*w₂/s^4*δ^2) := by
  have hne := abs_pos.mp (hs.trans_le ht)
  let w : Fin 4 → ℝ := ![w₁,δ,w₂,δ]
  have hw (i : Fin 4) : 0 ≤ w i := by fin_cases i <;> simp [w,h₁,h₂,hδ]
  have hh := hermite_cubic_section E q x y u v hx hu hne (rectangularBox w) measurableSet_Icc B hb hc
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ bot_le
  have hv : volume (rectangularBox w) = ENNReal.ofReal (∏ i, 2*w i) := by
    rw [←rectangularBox_volume w hw]
    exact (ofReal_measureReal (by exact measure_Icc_lt_top.ne)).symm
  have hpow : s^4 ≤ (x*v-y*u)^4 := (pow_le_pow_left₀ hs.le ht 4).trans_eq (by rw [Even.pow_abs (by decide : Even 4)])
  rw [hv,←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have HI := inv_anti₀ (pow_pos hs 4) hpow
  simp only [Fin.prod_univ_four,w,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.cons_val_three,Matrix.head_cons,Matrix.cons_val_fin_one]
  calc _ ≤ (s^4)⁻¹ * ((2*w₁)*(2*δ)*(2*w₂)*(2*δ)) := mul_le_mul_of_nonneg_right HI (by positivity)
       _ = _ := by ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
