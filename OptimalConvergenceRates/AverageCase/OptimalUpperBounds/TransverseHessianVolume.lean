import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TransverseHessianMean
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TrueJetBlockVolume

/-! The three true quadratic coefficients in a shallow frame. Two enter
small windows and the third is integrated against its translated reciprocal
height. A nonorthogonal change of binary coordinates has its exact cubic
Jacobian. -/

noncomputable section

open Set Metric MeasureTheory Matrix
open scoped ENNReal
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def transverseHessianWindow (M a b : ℝ) : Set (Fin 3 → ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0) ⁻¹'
    ((Icc (-M) M) ×ˢ rectangularBox ![a,b])

theorem transverse_hessian_window_iff (M a b : ℝ) (u : Fin 3 → ℝ) :
    u ∈ transverseHessianWindow M a b ↔ |u 0| ≤ M ∧ |u 1| ≤ a ∧ |u 2| ≤ b := by
  change (u 0 ∈ Icc (-M) M ∧ (fun i : Fin 2 ↦ u ((0 : Fin 3).succAbove i)) ∈ rectangularBox ![a,b]) ↔ _
  rw [Set.mem_Icc,←abs_le]
  apply and_congr_right
  intro _
  constructor
  · intro h
    exact ⟨abs_le.mpr ⟨h.1 0,h.2 0⟩,abs_le.mpr ⟨h.1 1,h.2 1⟩⟩
  · rintro ⟨ha,hb⟩
    constructor <;> intro i <;> fin_cases i
    · exact (abs_le.mp ha).1
    · exact (abs_le.mp hb).1
    · exact (abs_le.mp ha).2
    · exact (abs_le.mp hb).2

def transverseReciprocalHeight (K τ s u : ℝ) := K*τ^3/max τ |u+s|

theorem transverse_reciprocal_continuous (K s : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    Continuous (transverseReciprocalHeight K τ s) :=
  continuous_const.div (continuous_const.max (continuous_id.add continuous_const).abs)
    (fun _ ↦ (hτ.trans_le (le_max_left ..)).ne')

theorem transverse_hessian_window_mean {M a b K τ : ℝ} (hM : 0 ≤ M) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hK : 0 ≤ K) (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (s : ℝ) :
    (∫⁻ u in transverseHessianWindow M a b, ENNReal.ofReal (transverseReciprocalHeight K τ s (u 0))) ≤
      ENNReal.ofReal (4*a*b*(K*τ^3)*(2*M+2*Real.log τ⁻¹)) := by
  let T := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0
  let I := Icc (-M) M
  let W := rectangularBox ![a,b]
  let g := transverseReciprocalHeight K τ s
  have hc : Continuous g := transverse_reciprocal_continuous K s hτ
  have hg (u : ℝ) : 0 ≤ g u := by dsimp only [g,transverseReciprocalHeight]; positivity
  have hI : (∫ u in I, g u) ≤ K*τ^3*(2*M+2*Real.log τ⁻¹) := by
    have h := mul_le_mul_of_nonneg_left (affine_strip_mean hτ hτ₁ hM (-s)) (show 0 ≤ K*τ^2 by positivity)
    rw [←integral_const_mul] at h
    simp only [sub_neg_eq_add] at h
    apply le_trans _ (h.trans_eq (by ring))
    apply le_of_eq
    apply setIntegral_congr_fun measurableSet_Icc
    intro u _
    dsimp only [g,transverseReciprocalHeight]; ring
  have hw (i : Fin 2) : 0 ≤ (![a,b] : Fin 2 → ℝ) i := by fin_cases i <;> assumption
  have hvol : volume W=ENNReal.ofReal (4*a*b) := by
    rw [show W=rectangularBox ![a,b] from rfl,← ofReal_measureReal (by exact measure_Icc_lt_top.ne),
      rectangularBox_volume _ hw]
    congr 1
    simp only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
    ring
  have hT := volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0
  let f (z : ℝ × (Fin 2 → ℝ)) := ENNReal.ofReal (g z.1)
  have he := hT.setLIntegral_comp_preimage_emb T.measurableEmbedding f (I ×ˢ W)
  change (∫⁻ u in transverseHessianWindow M a b, ENNReal.ofReal (g (u 0))) = ∫⁻ z in I ×ˢ W, f z ∂volume.prod volume at he
  rw [he,setLIntegral_prod f (by exact (ENNReal.measurable_ofReal.comp (hc.measurable.comp measurable_fst)).aemeasurable)]
  simp only [f,setLIntegral_const,hvol]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal (hc.continuousOn.integrableOn_compact isCompact_Icc) (ae_of_all _ hg),
    ←ENNReal.ofReal_mul (integral_nonneg hg)]
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_right hI (by positivity : 0 ≤ 4*a*b)).trans_eq (by ring)

theorem transverse_quadratic_height_mean {x y u v M a b K τ s : ℝ} (hd : x*v-y*u ≠ 0)
    (hM : 0 ≤ M) (ha : 0 ≤ a) (hb : 0 ≤ b) (hK : 0 ≤ K) (hτ : 0 < τ) (hτ₁ : τ ≤ 1)
    (f : (Fin 3 → ℝ) → ℝ≥0∞)
    (hs : ∀ q, f q ≠ 0 → let z := (binaryFormChange 2 x y u v).mulVec q
      |z 0| ≤ M ∧ |z 1| ≤ a ∧ |z 2| ≤ b ∧ f q ≤ ENNReal.ofReal (transverseReciprocalHeight K τ s (z 0))) :
    (∫⁻ q, f q) ≤ ENNReal.ofReal (|(x*v-y*u)^3|)⁻¹ * ENNReal.ofReal (4*a*b*(K*τ^3)*(2*M+2*Real.log τ⁻¹)) := by
  let L := (binaryFormChange 2 x y u v).toLin'
  let W := transverseHessianWindow M a b
  let g (z : Fin 3 → ℝ) := ENNReal.ofReal (transverseReciprocalHeight K τ s (z 0))
  let J := ENNReal.ofReal (|(x*v-y*u)^3|)⁻¹
  have hL := L.continuous_of_finiteDimensional.measurable
  have hW : MeasurableSet W := ((measurableSet_Icc.prod measurableSet_Icc).preimage
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).measurable)
  have hg : Measurable g := ENNReal.measurable_ofReal.comp ((transverse_reciprocal_continuous K s hτ).measurable.comp (measurable_pi_apply 0))
  have hmap : volume.map L=J • volume := by
    ext E hE
    rw [Measure.map_apply hL hE,Measure.smul_apply]
    exact binaryFormChange_volume 2 hd E
  have he (q : Fin 3 → ℝ) : f q ≤ W.indicator g (L q) := by
    by_cases h : f q=0
    · rw [h]; exact bot_le
    obtain ⟨h₀,h₁,h₂,H⟩ := hs q h
    rw [indicator_of_mem ((transverse_hessian_window_iff M a b (L q)).mpr ⟨h₀,h₁,h₂⟩)]
    exact H
  apply (lintegral_mono he).trans
  rw [←lintegral_map (hg.indicator hW) hL,hmap,lintegral_smul_measure,lintegral_indicator hW]
  exact mul_le_mul_of_nonneg_left (transverse_hessian_window_mean hM ha hb hK hτ hτ₁ s) bot_le

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
