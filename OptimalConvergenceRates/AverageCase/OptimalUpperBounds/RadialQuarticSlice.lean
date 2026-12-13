import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.CriticalAxisVolume
import Mathlib.MeasureTheory.Group.Prod

/-! The radial fourth coefficient translates all critical values on the unit
circle by the same amount. A shallow critical value of width b therefore
costs one factor of b, even if its direction varies across the event. -/

noncomputable section
open Set Metric Matrix Finset MeasureTheory
open scoped ENNReal
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def radialQuartic (s : ℝ) (v : Fin 4 → ℝ) : Fin 5 → ℝ := ![s,v 0,v 1+2*s,v 2,v 3+s]

theorem radialQuartic_value (s : ℝ) (v : Fin 4 → ℝ) (x y : ℝ) :
    binaryQuarticValue (radialQuartic s v) x y =
      binaryQuarticValue (radialQuartic 0 v) x y+s*(x^2+y^2)^2 := by
  simp [radialQuartic, binaryQuarticValue]
  ring

theorem radialQuartic_slope (s : ℝ) (v : Fin 4 → ℝ) :
    quarticSlopePoly (radialQuartic s v) = quarticSlopePoly (radialQuartic 0 v) := by
  apply Polynomial.funext
  intro t
  rw [quarticSlopePoly_eval, quarticSlopePoly_eval]
  simp [radialQuartic, angularQuarticSlope] <;> ring

theorem radialQuartic_preserving :
    MeasurePreserving (fun w : ℝ × (Fin 4 → ℝ) ↦ radialQuartic w.1 w.2) volume volume := by
  let v : Fin 4 → ℝ := ![0,2,0,1]
  let g (s : ℝ) (u : Fin 4 → ℝ) := s • v + u
  have hm : MeasurePreserving (fun w : ℝ × (Fin 4 → ℝ) ↦ (w.1,g w.1 w.2)) volume volume :=
    (MeasurePreserving.id volume).skew_product (g := g) (μc := volume) (μd := volume)
      (by dsimp [g, Function.uncurry]; fun_prop) (Filter.Eventually.of_forall (fun s ↦ map_add_left_eq_self volume (s • v)))
  let T := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 5 ↦ ℝ) 0
  have hT := (volume_preserving_piFinSuccAbove (fun _ : Fin 5 ↦ ℝ) 0).symm T
  have he : T.symm ∘ (fun w : ℝ × (Fin 4 → ℝ) ↦ (w.1,g w.1 w.2)) =
      fun w ↦ radialQuartic w.1 w.2 := by
    funext w i
    change @Fin.insertNth 4 (fun _ ↦ ℝ) 0 w.1 (g w.1 w.2) i = _
    rw [Fin.insertNth_zero']
    fin_cases i
    · rfl
    · change w.1*0 + w.2 0 = w.2 0
      ring
    · change w.1*2 + w.2 1 = w.2 1 + 2*w.1
      ring
    · change w.1*0 + w.2 2 = w.2 2
      ring
    · change w.1*1 + w.2 3 = w.2 3+w.1
      ring
  exact he ▸ hT.comp hm

theorem radial_quartic_slice_volume (E : Set (Fin 5 → ℝ)) (hE : MeasurableSet E)
    {D b : ℝ} (hD : 0 ≤ D) (hb : 0 ≤ b) (hbound : ∀ q ∈ E, ‖q‖ ≤ D)
    (hweak : ∀ q ∈ E, quarticSlopePoly q ≠ 0 ∧ ∃ u : Fin 2 → ℝ,
      u 0^2+u 1^2 = 1 ∧ quarticAngularDerivative q (u 0) (u 1) = 0 ∧
        |binaryQuarticValue q (u 0) (u 1)| ≤ b) :
    volume E ≤ ENNReal.ofReal (20*b) * ENNReal.ofReal ((6*D)^4) := by
  classical
  let Z := (fun w : ℝ × (Fin 4 → ℝ) ↦ radialQuartic w.1 w.2) ⁻¹' E
  have hZ : MeasurableSet Z := radialQuartic_preserving.measurable hE
  have hsupp (v : Fin 4 → ℝ) (s : ℝ) (h : radialQuartic s v ∈ E) : ‖v‖ ≤ 3*D := by
    have H (i : Fin 5) := abs_le.mp ((norm_le_pi_norm (radialQuartic s v) i).trans (hbound _ h))
    have h₀ := H 0
    have h₁ := H 1
    have h₂ := H 2
    have h₃ := H 3
    have h₄ := H 4
    change -D ≤ s ∧ s ≤ D at h₀
    change -D ≤ v 0 ∧ v 0 ≤ D at h₁
    change -D ≤ v 1+2*s ∧ v 1+2*s ≤ D at h₂
    change -D ≤ v 2 ∧ v 2 ≤ D at h₃
    change -D ≤ v 3+s ∧ v 3+s ≤ D at h₄
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    apply abs_le.mpr
    fin_cases i
    · change - (3*D) ≤ v 0 ∧ v 0 ≤ 3*D
      constructor <;> linarith [h₁.1, h₁.2]
    · change - (3*D) ≤ v 1 ∧ v 1 ≤ 3*D
      constructor <;> linarith [h₂.1, h₂.2, h₀.1, h₀.2]
    · change - (3*D) ≤ v 2 ∧ v 2 ≤ 3*D
      constructor <;> linarith [h₃.1, h₃.2]
    · change - (3*D) ≤ v 3 ∧ v 3 ≤ 3*D
      constructor <;> linarith [h₄.1, h₄.2, h₀.1, h₀.2]
  let K := closedBall (0 : Fin 4 → ℝ) (3*D)
  have hslice (v : Fin 4 → ℝ) : volume ((fun s : ℝ ↦ (s,v)) ⁻¹' Z) ≤
      K.indicator (fun _ ↦ ENNReal.ofReal (20*b)) v := by
    by_cases hv : v ∈ K
    · rw [indicator_of_mem hv]
      let q := radialQuartic 0 v
      let S := quarticCriticalAxes q
      let val (u : Fin 2 → ℝ) := binaryQuarticValue q (u 0) (u 1)
      let I (u : Fin 2 → ℝ) := Icc (-b-val u) (b-val u)
      have hsub : (fun s : ℝ ↦ (s,v)) ⁻¹' Z ⊆ ⋃ u ∈ S, I u := by
        intro s hs
        obtain ⟨hp,u,hu,hc,hw⟩ := hweak (radialQuartic s v) hs
        have hmem := mem_quarticCriticalAxes hp hu hc
        have hsame : quarticCriticalAxes (radialQuartic s v) = S := by
          unfold quarticCriticalAxes; rw [radialQuartic_slope]; rfl
        rw [radialQuartic_value, hu, one_pow, mul_one] at hw
        obtain ⟨hl,hh⟩ := abs_le.mp hw
        exact mem_iUnion.mpr ⟨u,mem_iUnion.mpr ⟨hsame ▸ hmem,
          show -b-val u ≤ s ∧ s ≤ b-val u by dsimp [val,q]; constructor <;> linarith⟩⟩
      apply (measure_mono hsub).trans ((measure_biUnion_finset_le S I).trans ?_)
      have hvol (u) : volume (I u) = ENNReal.ofReal (2*b) := by
        dsimp only [I]
        rw [Real.volume_Icc]; congr 1; ring
      simp only [hvol, sum_const, nsmul_eq_mul]
      have hcard : (S.card : ℝ≥0∞) ≤ 10 := by exact_mod_cast quarticCriticalAxes_card q
      apply (mul_le_mul_of_nonneg_right hcard bot_le).trans_eq
      rw [show (10 : ℝ≥0∞) = ENNReal.ofReal 10 by norm_num, ←ENNReal.ofReal_mul (by norm_num)]
      congr 1; ring
    · rw [indicator_of_notMem hv]
      have hem : (fun s : ℝ ↦ (s,v)) ⁻¹' Z = ∅ := eq_empty_iff_forall_notMem.mpr
        (fun s hs ↦ hv (mem_closedBall_zero_iff.mpr (hsupp v s hs)))
      simp [hem]
  rw [←radialQuartic_preserving.measure_preimage hE.nullMeasurableSet]
  change (volume.prod volume) Z ≤ _
  rw [Measure.prod_apply_symm hZ]
  apply (lintegral_mono hslice).trans_eq
  rw [lintegral_indicator isClosed_closedBall.measurableSet, setLIntegral_const]
  rw [Real.volume_pi_closedBall _ (by positivity)]
  congr 2
  simp [Fintype.card_fin]
  <;> ring

/-- Bounded fourth-order coefficients with a shallow nonradial critical direction. -/
def shallowCriticalQuartics (D b : ℝ) : Set (Fin 5 → ℝ) :=
  {q | ‖q‖ ≤ D ∧ quarticSlopePoly q ≠ 0 ∧ ∃ u : Fin 2 → ℝ,
    u 0^2+u 1^2=1 ∧ quarticAngularDerivative q (u 0) (u 1)=0 ∧
      |binaryQuarticValue q (u 0) (u 1)| ≤ b}

theorem measurableSet_shallowCriticalQuartics (D b : ℝ) :
    MeasurableSet (shallowCriticalQuartics D b) := by
  let U := {u : Fin 2 → ℝ | u 0^2+u 1^2=1}
  have hU : IsClosed U := isClosed_eq (by fun_prop) continuous_const
  have hc : IsCompact U := (isCompact_closedBall (0 : Fin 2 → ℝ) 1).of_isClosed_subset hU
    (fun u hu ↦ mem_closedBall_zero_iff.mpr (vertexFrame_norm hu).1)
  letI : CompactSpace U := isCompact_iff_compactSpace.mp hc
  let H : Set ((Fin 5 → ℝ) × U) := {w | quarticAngularDerivative w.1 (w.2.1 0) (w.2.1 1)=0 ∧
    |binaryQuarticValue w.1 (w.2.1 0) (w.2.1 1)| ≤ b}
  have hu (i : Fin 2) : Continuous (fun w : (Fin 5 → ℝ) × U ↦ w.2.1 i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  have hq (i : Fin 5) : Continuous (fun w : (Fin 5 → ℝ) × U ↦ w.1 i) :=
    (continuous_apply i).comp continuous_fst
  have ha : Continuous (fun w : (Fin 5 → ℝ) × U ↦
      quarticAngularDerivative w.1 (w.2.1 0) (w.2.1 1)) := by
    unfold quarticAngularDerivative
    fun_prop (disch := assumption)
  have hv : Continuous (fun w : (Fin 5 → ℝ) × U ↦
      binaryQuarticValue w.1 (w.2.1 0) (w.2.1 1)) := by
    unfold binaryQuarticValue
    fun_prop (disch := assumption)
  have hH : IsClosed H := (isClosed_eq ha continuous_const).inter (isClosed_le hv.abs continuous_const)
  have heq : {q : Fin 5 → ℝ | quarticSlopePoly q = 0} =
      ⋂ s : ℝ, {q | angularQuarticSlope q s = 0} := by
    ext q
    simp only [mem_setOf_eq, mem_iInter]
    constructor
    · intro h s
      rw [← quarticSlopePoly_eval, h]; simp
    · intro h
      exact Polynomial.funext fun s ↦ by rw [quarticSlopePoly_eval, h]; simp
  have hz : IsClosed {q : Fin 5 → ℝ | quarticSlopePoly q = 0} := by
    rw [heq]
    exact isClosed_iInter fun s ↦ isClosed_eq (by unfold angularQuarticSlope; fun_prop) continuous_const
  have he : shallowCriticalQuartics D b =
      {q : Fin 5 → ℝ | ‖q‖ ≤ D} ∩ ({q | quarticSlopePoly q = 0}ᶜ ∩ (Prod.fst '' H)) := by
    ext q
    constructor
    · rintro ⟨hd,hp,u,hu,ha,hb⟩
      exact ⟨hd,hp,(q,⟨u,hu⟩),⟨ha,hb⟩,rfl⟩
    · rintro ⟨hd,hp,⟨p,u⟩,h,rfl⟩
      exact ⟨hd,hp,u.1,u.2,h.1,h.2⟩
  rw [he]
  exact (isClosed_le continuous_norm continuous_const).measurableSet.inter
    (hz.measurableSet.compl.inter (isClosedMap_fst_of_compactSpace H hH).measurableSet)

theorem volume_shallowCriticalQuartics {D b : ℝ} (hD : 0 ≤ D) (hb : 0 ≤ b) :
    volume (shallowCriticalQuartics D b) ≤ ENNReal.ofReal (20*b) * ENNReal.ofReal ((6*D)^4) :=
  radial_quartic_slice_volume _ (measurableSet_shallowCriticalQuartics D b) hD hb
    (fun _ h ↦ h.1) (fun _ h ↦ h.2)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
