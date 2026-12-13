import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TiltGrowth
import Mathlib.Topology.Maps.Proper.Basic

/-! A measurable optimal tilt-growth modulus and a uniform bound for its lower tail. -/

noncomputable section

open MeasureTheory Set Metric
open scoped InnerProductSpace
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem HasQuadraticGrowth.mono {K : Set TiltPlane} {P : TiltPlane → ℝ} {a : TiltPlane}
    {s t : ℝ} (h : HasQuadraticGrowth P K t a) (hle : s ≤ t) : HasQuadraticGrowth P K s a := by
  obtain ⟨x,hx,h⟩ := h
  exact ⟨x,hx,fun y hy ↦ (mul_le_mul_of_nonneg_right hle (sq_nonneg _)).trans (h y hy)⟩

theorem hasQuadraticGrowth_zero {K : Set TiltPlane} (hK : IsCompact K) (hne : K.Nonempty)
    {P : TiltPlane → ℝ} (hP : ContinuousOn P K) (a : TiltPlane) : HasQuadraticGrowth P K 0 a := by
  have hc : ContinuousOn (tiltedObjective P a) K := hP.sub (continuous_const.inner continuous_id).continuousOn
  obtain ⟨x,hx,hm⟩ := hK.exists_isMinOn hne hc
  exact ⟨x,hx,fun y hy ↦ by simpa using sub_nonneg.mpr (show tiltedObjective P a x ≤ tiltedObjective P a y from hm hy)⟩

theorem isClosed_growthGraph {K : Set TiltPlane} (hK : IsCompact K) {P : TiltPlane → ℝ}
    (hP : ContinuousOn P K) : IsClosed {z : ℝ × TiltPlane | HasQuadraticGrowth P K z.1 z.2} := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let S := ⋂ y : K, {p : (ℝ × TiltPlane) × K |
    p.1.1 * ‖y.val-p.2.val‖^2 ≤ tiltedObjective P p.1.2 y.val - tiltedObjective P p.1.2 p.2.val}
  have hc : IsClosed S := by
    apply isClosed_iInter
    intro y
    apply isClosed_le
    · fun_prop
    · dsimp [tiltedObjective]
      exact (continuous_const.sub ((continuous_snd.comp continuous_fst).inner continuous_const)).sub
        ((hP.restrict.comp continuous_snd).sub ((continuous_snd.comp continuous_fst).inner
          (continuous_subtype_val.comp continuous_snd)))
  convert isClosedMap_fst_of_compactSpace S hc using 1
  ext z
  constructor
  · rintro ⟨x,hx,hm⟩
    exact ⟨(z,⟨x,hx⟩),mem_iInter.mpr (fun y ↦ hm y.val y.property),rfl⟩
  · rintro ⟨⟨p,x⟩,hp,rfl⟩
    exact ⟨x.val,x.property,fun y hy ↦ mem_iInter.mp hp ⟨y,hy⟩⟩

def tiltModulus (P : TiltPlane → ℝ) (K : Set TiltPlane) (a : TiltPlane) : ℝ :=
  sSup {s : ℝ | s ∈ Icc 0 1 ∧ HasQuadraticGrowth P K s a}

theorem tiltModulus_spec {K : Set TiltPlane} (hK : IsCompact K) (hne : K.Nonempty)
    {P : TiltPlane → ℝ} (hP : ContinuousOn P K) (a : TiltPlane) :
    tiltModulus P K a ∈ Icc 0 1 ∧ HasQuadraticGrowth P K (tiltModulus P K a) a := by
  let S := {s : ℝ | s ∈ Icc 0 1 ∧ HasQuadraticGrowth P K s a}
  have hclosed : IsClosed S := isClosed_Icc.inter ((isClosed_growthGraph hK hP).preimage
    (continuous_id.prodMk continuous_const))
  have hs : S.Nonempty := ⟨0,⟨le_rfl,zero_le_one⟩,hasQuadraticGrowth_zero hK hne hP a⟩
  exact hclosed.csSup_mem hs ⟨1,fun _ h ↦ h.1.2⟩

theorem le_tiltModulus_iff {K : Set TiltPlane} (hK : IsCompact K) (hne : K.Nonempty)
    {P : TiltPlane → ℝ} (hP : ContinuousOn P K) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (a : TiltPlane) :
    t ≤ tiltModulus P K a ↔ HasQuadraticGrowth P K t a := by
  constructor
  · exact (tiltModulus_spec hK hne hP a).2.mono
  · exact fun h ↦ le_csSup ⟨1, fun _ hs ↦ hs.1.2⟩ ⟨ht,h⟩

theorem measurable_tiltModulus {K : Set TiltPlane} (hK : IsCompact K) (hne : K.Nonempty)
    {P : TiltPlane → ℝ} (hP : ContinuousOn P K) : Measurable (tiltModulus P K) := by
  apply measurable_of_Iio
  intro t
  by_cases ht : 0 ≤ t
  · by_cases ht' : t ≤ 1
    · have he : tiltModulus P K ⁻¹' Iio t = {a | HasQuadraticGrowth P K t a}ᶜ := by
        ext a
        exact lt_iff_not_ge.trans (not_congr (le_tiltModulus_iff hK hne hP ⟨ht,ht'⟩ a))
      rw [he]
      exact ((isClosed_growthGraph hK hP).preimage (continuous_const.prodMk continuous_id)).measurableSet.compl
    · have he : tiltModulus P K ⁻¹' Iio t = univ := eq_univ_of_forall fun a ↦
        (tiltModulus_spec hK hne hP a).1.2.trans_lt (lt_of_not_ge ht')
      simp [he]
  · have he : tiltModulus P K ⁻¹' Iio t = ∅ := eq_empty_iff_forall_notMem.mpr fun a ↦
      not_lt_of_ge ((le_of_not_ge ht).trans (tiltModulus_spec hK hne hP a).1.1)
    simp [he]

theorem area_tiltModulus_lt {K : Set TiltPlane} (hK : IsCompact K) (hne : K.Nonempty)
    {P : TiltPlane → ℝ} (hP : ContinuousOn P K) {D b t : ℝ} (hb : 0 ≤ b) (ht : 0 < t)
    (ht1 : t ≤ 1) (hD : ∀ x ∈ K, ‖x‖ ≤ D) (a₀ : TiltPlane) :
    volume.real {a ∈ closedBall a₀ b | tiltModulus P K a < t} ≤ 4*Real.pi*D*t*b := by
  obtain ⟨S,hS,hsub,hgrowth,harea⟩ := planar_tilt_quadratic_growth hK hne hP hb ht hD a₀
  apply le_trans _ harea
  apply measureReal_mono (s₂ := closedBall a₀ b \ S) (h₂ := measure_ne_top_of_subset
    sdiff_subset (isCompact_closedBall a₀ b).measure_ne_top)
  intro a ha
  exact ⟨ha.1,fun h ↦ (not_le_of_gt ha.2) ((le_tiltModulus_iff hK hne hP ⟨ht.le,ht1⟩ a).mpr (hgrowth a h))⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
