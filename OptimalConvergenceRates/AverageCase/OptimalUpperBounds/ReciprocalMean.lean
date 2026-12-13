import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TiltModulus
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The logarithmic cost of reciprocal growth moduli and small physical coefficients. -/

noncomputable section

open MeasureTheory Set Metric
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- A linear small-ball estimate bounds a truncated reciprocal moment at its endpoint. -/
theorem reciprocal_mean_of_linear_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {g : Ω → ℝ} (hg : Measurable g) {C ε : ℝ} (hε : 0 < ε)
    (hε₁ : ε ≤ 1) (htail : ∀ t : ℝ, 0 < t → t ≤ 1 → μ.real {x | g x < t} ≤ C*t) :
    (∫ x, (max ε (g x))⁻¹ ∂μ) ≤ μ.real univ + C*Real.log ε⁻¹ := by
  let F (x : Ω) := (max ε (g x))⁻¹
  let A (t : ℝ) := μ.real {x | t < F x}
  have hpos (x) : 0 < max ε (g x) := hε.trans_le (le_max_left ..)
  have hF (x) : F x ≤ ε⁻¹ := (inv_le_inv₀ (hpos _) hε).mpr (le_max_left ..)
  have hF₀ (x) : 0 ≤ F x := (inv_pos.mpr (hpos x)).le
  have hint : Integrable F μ := Integrable.of_bound ((measurable_const.max hg).inv.aestronglyMeasurable)
    ε⁻¹ (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs, abs_of_nonneg (hF₀ x)] using hF x)
  have hA : Antitone A := fun _ _ h ↦ measureReal_mono (fun _ hx ↦ h.trans_lt hx)
  have he : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε₁
  have hle : (∫ x, F x ∂μ) = ∫ t in (0:ℝ)..ε⁻¹, A t := by
    rw [hint.integral_eq_integral_meas_lt (ae_of_all _ hF₀), intervalIntegral.integral_of_le (inv_pos.mpr hε).le]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    intro t ht
    have hu : ε⁻¹ < t := by
      by_contra! h
      exact ht.2 ⟨ht.1,h⟩
    have hempty : {x | t < F x} = ∅ := eq_empty_iff_forall_notMem.mpr
      fun x ↦ not_lt.mpr ((hF x).trans hu.le)
    simp [hempty]
  have hsmall : (∫ t in (0:ℝ)..1, A t) ≤ μ.real univ := by
    calc _ ≤ ∫ _t in (0:ℝ)..1, μ.real univ := intervalIntegral.integral_mono_on zero_le_one
           hA.intervalIntegrable intervalIntegrable_const (fun _ _ ↦ measureReal_mono (subset_univ _))
         _ = _ := by simp
  have hc : ContinuousOn (fun t : ℝ ↦ C * t⁻¹) (uIcc 1 ε⁻¹) := by
    apply continuousOn_const.mul
    apply continuousOn_id.inv₀
    intro t ht
    rw [uIcc_of_le he] at ht
    exact (zero_lt_one.trans_le ht.1).ne'
  have hlarge : (∫ t in (1:ℝ)..ε⁻¹, A t) ≤ C*Real.log ε⁻¹ := by
    calc _ ≤ ∫ t in (1:ℝ)..ε⁻¹, C*t⁻¹ := by
           apply intervalIntegral.integral_mono_on he hA.intervalIntegrable hc.intervalIntegrable
           intro t ht
           have h₀ : 0 < t := zero_lt_one.trans_le ht.1
           apply le_trans _ (htail t⁻¹ (inv_pos.mpr h₀) ((inv_le_one₀ h₀).mpr ht.1))
           refine measureReal_mono ?_ (measure_ne_top _ _)
           intro x hx
           exact (le_max_right ε (g x)).trans_lt ((lt_inv_comm₀ h₀ (hpos x)).mp hx)
         _ = _ := by rw [intervalIntegral.integral_const_mul, integral_inv_of_pos zero_lt_one (inv_pos.mpr hε), div_one]
  rw [← show (∫ x, F x ∂μ) = (∫ x, (max ε (g x))⁻¹ ∂μ) from rfl, hle,
    ← intervalIntegral.integral_add_adjacent_intervals hA.intervalIntegrable hA.intervalIntegrable]
  exact add_le_add hsmall hlarge

/-- The expected capped height `η²/max(η,λ)` over a disk of planar tilts. -/
theorem planar_tilt_height_mean {K : Set TiltPlane} (hK : IsCompact K) (hne : K.Nonempty)
    {P : TiltPlane → ℝ} (hP : ContinuousOn P K) {D b η : ℝ} (hb : 0 ≤ b) (hη : 0 < η)
    (hη₁ : η ≤ 1) (hD : ∀ x ∈ K, ‖x‖ ≤ D) (a₀ : TiltPlane) :
    (∫ a in closedBall a₀ b, η^2 * (max η (tiltModulus P K a))⁻¹) ≤
      η^2*(volume.real (closedBall a₀ b) + (4*Real.pi*D*b)*Real.log η⁻¹) := by
  let s := closedBall a₀ b
  let μ := volume.restrict s
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (isCompact_closedBall a₀ b).measure_ne_top
  have h := reciprocal_mean_of_linear_tail μ (measurable_tiltModulus hK hne hP) hη hη₁
    (C := 4*Real.pi*D*b) (by
      intro t ht ht₁
      rw [show μ = volume.restrict (closedBall a₀ b) from rfl, measureReal_restrict_apply' measurableSet_closedBall, inter_comm]
      exact (area_tiltModulus_lt hK hne hP hb ht ht₁ hD a₀).trans_eq (by ring))
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simpa only [μ, s, measureReal_restrict_apply_univ] using h

/-- The small physical-fifth coefficient contributes at most one logarithm even
when its zero lies in the integration interval. The bound is uniform in the zero. -/
theorem affine_strip_mean {ε B : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hB : 0 ≤ B)
    (u₀ : ℝ) : (∫ u in Icc (-B) B, ε*(max ε |u-u₀|)⁻¹) ≤ ε*(2*B+2*Real.log ε⁻¹) := by
  let μ := (volume : Measure ℝ).restrict (Icc (-B) B)
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_ne_top
  have h := reciprocal_mean_of_linear_tail μ (g := fun u ↦ |u-u₀|) (by fun_prop) hε hε₁
    (C := 2) (by
      intro t ht _
      rw [show μ = volume.restrict (Icc (-B) B) from rfl, measureReal_restrict_apply' measurableSet_Icc]
      have hset : {u : ℝ | |u-u₀| < t} ∩ Icc (-B) B ⊆ Ioo (u₀-t) (u₀+t) := by
        intro u hu
        obtain ⟨hl,hr⟩ := abs_lt.mp (show |u-u₀| < t from hu.1)
        exact ⟨by linarith, by linarith⟩
      apply (measureReal_mono hset (isBounded_Ioo _ _).measure_lt_top.ne).trans
      rw [Real.volume_real_Ioo_of_le (by linarith)]
      linarith)
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ hε.le
  simpa only [μ, measureReal_restrict_apply_univ, Real.volume_real_Icc_of_le (show -B ≤ B by linarith),
    sub_neg_eq_add, two_mul] using h

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
