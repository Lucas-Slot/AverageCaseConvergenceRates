import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FlagSlotCoordinates
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FlagSampling
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ScaleBudgets
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! A measurable majorant for the moving point and flag event. Fubini bounds it
using only the Gaussian density at fixed physical centers and sampled frames. -/

noncomputable section

open MeasureTheory Set Metric Finset
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

variable {Θ : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]

def sampledFlagJetSet {h d : ℕ} (hd : 3 ≤ 2*d) (K : Set Θ)
    (p : Θ → AffineParameters (3+h)) (B A r a : ℝ) : Set (Form ((3+h)+1) (2*d) × Θ) :=
  {u | u.2 ∈ K ∧ ‖u.1‖ ≤ B ∧ ∀ j : DerivativeSlot h,
    |movingTaylorBlock (u.1,p u.2) (derivativeSlotEmbedding hd j)| ≤ A*jetWidth r a (slotKind j)}

theorem measurableSet_sampledFlagJetSet {h d : ℕ} (hd : 3 ≤ 2*d) {K : Set Θ}
    (hK : MeasurableSet K) {p : Θ → AffineParameters (3+h)} (hp : Measurable p) (B A r a : ℝ) :
    MeasurableSet (sampledFlagJetSet hd K p B A r a) := by
  apply (hK.preimage measurable_snd).inter
  apply (measurableSet_le measurable_fst.norm measurable_const).inter
  rw [show (fun u : Form ((3+h)+1) (2*d) × Θ ↦ ∀ j : DerivativeSlot h,
      |movingTaylorBlock (u.1,p u.2) (derivativeSlotEmbedding hd j)| ≤ A*jetWidth r a (slotKind j)) =
      ⋂ j : DerivativeSlot h, {u | |movingTaylorBlock (u.1,p u.2) (derivativeSlotEmbedding hd j)| ≤
        A*jetWidth r a (slotKind j)} from Set.setOf_forall _]
  apply MeasurableSet.iInter
  intro j
  have hm := (continuous_movingTaylorBlock (3+h) d 3).measurable.comp
    (measurable_fst.prodMk (hp.comp measurable_snd))
  exact measurableSet_le ((continuous_abs.measurable.comp ((measurable_pi_apply (derivativeSlotEmbedding hd j)).comp hm))) measurable_const

/-- After division by the physical sampling volume the exponent of the hard dimension
cancels. The witness event may be any subset of the measurable section-volume
majorant, without a measurable selection of an adapted flag. -/
theorem moving_flag_incidence {h d : ℕ} (hd : 3 ≤ 2*d) (ν : Measure Θ) [SFinite ν]
    {K : Set Θ} (hK : MeasurableSet K) (hfin : ν K ≠ ⊤)
    {p : Θ → AffineParameters (3+h)} (hp : Measurable p) (B A c : ℝ)
    (hA : 0 ≤ A) (hc : 0 < c)
    (hframe : ∀ t ∈ K, ∃ U : ChartFrame (3+h), p t = (frameParameters (p t).1 U).1 ∧
      ‖frameParameters (p t).1 U‖ ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r a : ℝ), 0 < r → 0 < a →
      ∀ S : Set (Form ((3+h)+1) (2*d)),
      (∀ G ∈ S, ENNReal.ofReal ((2*c)^((h+4)*(h+3))*(r^(6+4*h)*a^h/a^3)) ≤
        ν (Prod.mk G ⁻¹' sampledFlagJetSet hd K p B A r a)) →
      law ((3+h)+1) (2*d) S ≤ ENNReal.ofReal (C * r^14*a^14) := by
  obtain ⟨C,hC,H⟩ := cubic_flag_probability (h := h) hd B
  let V := (ν K).toReal
  let m := (2*c)^((h+4)*(h+3))
  let J := (2*A)^Fintype.card (FlagJetSlots h)
  let C' := C*J*V/m
  have hm : 0 < m := by dsimp [m]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨max C' 1,zero_lt_one.trans_le (le_max_right ..),?_⟩
  intro r a hr ha S hthick
  let E := sampledFlagJetSet hd K p B A r a
  let μ := law ((3+h)+1) (2*d)
  let b := r^(6+4*h)*a^h/a^3
  let v := r^(20+4*h)*a^(11+h)
  have hb : 0 < b := by dsimp [b]; positivity
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hsc : v/b = r^14*a^14 := incidence_scale hr ha h
  have hE : MeasurableSet E := measurableSet_sampledFlagJetSet hd hK hp B A r a
  have hmass (t : Θ) : μ ((fun G ↦ (G,t)) ⁻¹' E) ≤
      K.indicator (fun _ ↦ ENNReal.ofReal (C*J*v)) t := by
    by_cases ht : t ∈ K
    · obtain ⟨U,hu,hB⟩ := hframe t ht
      rw [indicator_of_mem ht]
      have he := H r a A hr.le ha.le hA (p t).1 U hB
      apply (measure_mono (t := {G | ‖G‖ ≤ B ∧ ∀ j : DerivativeSlot h,
        |projectiveTaylorBlock hd (p t).1 U G (derivativeSlotEmbedding hd j)| ≤ A*jetWidth r a (slotKind j)}) ?_).trans
      · convert he using 2 <;> dsimp [J,v] <;> ring
      · intro G hG
        refine ⟨hG.2.1,?_⟩
        intro j
        have h := hG.2.2 j
        change |movingTaylorBlock (G,p t) _| ≤ _ at h
        rwa [hu, movingTaylorBlock_eq hd] at h
    · rw [indicator_of_notMem ht]
      have he : (fun G ↦ (G,t)) ⁻¹' E = ∅ := eq_empty_iff_forall_notMem.mpr (fun G hG ↦ ht hG.1)
      simp [he]
  have hprod : (μ.prod ν) E ≤ ENNReal.ofReal (C*J*v*V) := by
    rw [Measure.prod_apply_symm hE]
    apply (lintegral_mono hmass).trans_eq
    rw [lintegral_indicator hK, setLIntegral_const, ← ENNReal.ofReal_toReal hfin,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ C*J*v)]
  have heps : 0 < ENNReal.ofReal (m*b) := ENNReal.ofReal_pos.mpr (mul_pos hm hb)
  have hμ : μ S ≤ ENNReal.ofReal (C*J*v*V) / ENNReal.ofReal (m*b) := by
    apply (measure_mono (t := {G | ENNReal.ofReal (m*b) ≤ ν (Prod.mk G ⁻¹' E)}) hthick).trans
    apply (meas_ge_le_lintegral_div (measurable_measure_prodMk_left hE).aemeasurable heps.ne'
      ENNReal.ofReal_ne_top).trans
    rw [← Measure.prod_apply hE]
    gcongr
  apply hμ.trans
  rw [← ENNReal.ofReal_div_of_pos (mul_pos hm hb)]
  apply ENNReal.ofReal_le_ofReal
  calc C*J*v*V/(m*b) = C'*(v/b) := by dsimp [C']; ring
       _ = C'*(r^14*a^14) := by rw [hsc]
       _ ≤ max C' 1*(r^14*a^14) := mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)
       _ = _ := by ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
