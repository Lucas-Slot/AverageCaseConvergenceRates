import OptimalConvergenceRates.StretchedExponentialConvergence.GevreyCutoffBounds
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Periodic quantitative Gevrey cutoffs

When the outer radius is less than one half, the integer translates of the compact
cutoff have disjoint supports. Locally their sum is a single translate, so periodization
preserves both the amplitude and the derivative base without a counting factor.
-/

noncomputable section

open scoped ContDiff Topology

namespace OptimalConvergenceRates.StretchedExponentialConvergence

/-- Integer periodization of the compact flat cutoff. -/
def periodicFlatBump (a : ℕ) (inner outer x : ℝ) : ℝ :=
  ∑' m : ℤ, flatBump a inner outer (x + (m : ℝ))

theorem periodicFlatBump_periodic (a : ℕ) (inner outer : ℝ) :
    Function.Periodic (periodicFlatBump a inner outer) 1 := by
  intro x
  unfold periodicFlatBump
  calc
    (∑' m : ℤ, flatBump a inner outer (x + 1 + (m : ℝ))) =
        ∑' m : ℤ, flatBump a inner outer (x + ((m + 1 : ℤ) : ℝ)) := by
      apply tsum_congr
      intro m
      congr 1
      push_cast
      ring
    _ = ∑' m : ℤ, flatBump a inner outer (x + (m : ℝ)) :=
      (Equiv.addRight (1 : ℤ)).tsum_eq
        (fun m : ℤ ↦ flatBump a inner outer (x + (m : ℝ)))

/-- Every real point has an integer translate in the centered unit interval. -/
theorem exists_int_shift_abs_le_half (x : ℝ) :
    ∃ m : ℤ, |x + (m : ℝ)| ≤ 1 / 2 := by
  refine ⟨-Int.floor (x + 1 / 2), ?_⟩
  rw [Int.cast_neg]
  apply abs_le.mpr
  have hlo := Int.floor_le (x + 1 / 2)
  have hhi := Int.lt_floor_add_one (x + 1 / 2)
  constructor <;> linarith

theorem flatBump_zero_of_outer_le_abs {a : ℕ} (ha : Odd a) {inner outer x : ℝ}
    (hio : inner < outer) (hx : outer ≤ |x|) : flatBump a inner outer x = 0 := by
  rcases le_abs.mp hx with hx | hx
  · exact flatBump_zero_of_outer_le ha hio hx
  · exact flatBump_zero_of_le_neg_outer ha hio (by linarith)

/-- All other integer translates stay at distance at least one half. -/
theorem half_le_abs_other_int_shift {x : ℝ} {m n : ℤ}
    (hx : |x + (n : ℝ)| ≤ 1 / 2) (hm : m ≠ n) : 1 / 2 ≤ |x + (m : ℝ)| := by
  have hint : (1 : ℤ) ≤ |m - n| := by
    have hpos : (0 : ℤ) < |m - n| := abs_pos.mpr (sub_ne_zero.mpr hm)
    omega
  have hreal : (1 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| := by exact_mod_cast hint
  have htri : |(m : ℝ) - (n : ℝ)| ≤ |x + (m : ℝ)| + |x + (n : ℝ)| := by
    convert abs_sub (x + (m : ℝ)) (x + (n : ℝ)) using 1
    congr 1
    ring
  linarith

/-- Near a centered representative, the periodization is precisely one translate. -/
theorem periodicFlatBump_eventuallyEq_translate {a : ℕ} (ha : Odd a)
    {inner outer x : ℝ} (hio : inner < outer) (houter : outer < 1 / 2)
    (n : ℤ) (hx : |x + (n : ℝ)| ≤ 1 / 2) :
    periodicFlatBump a inner outer =ᶠ[𝓝 x]
      (fun y ↦ flatBump a inner outer (y + (n : ℝ))) := by
  have hnear : ∀ᶠ y in 𝓝 x, |y - x| < 1 / 2 - outer := by
    have hb : ∀ᶠ y in 𝓝 x, y ∈ Metric.ball x (1 / 2 - outer) :=
      Metric.ball_mem_nhds x (sub_pos.mpr houter)
    filter_upwards [hb] with y hy
    simpa only [Metric.mem_ball, Real.dist_eq] using hy
  filter_upwards [hnear] with y hy
  unfold periodicFlatBump
  apply tsum_eq_single n
  intro m hm
  apply flatBump_zero_of_outer_le_abs ha hio
  have hsep := half_le_abs_other_int_shift hx hm
  have htri : |x + (m : ℝ)| ≤ |y + (m : ℝ)| + |y - x| := by
    calc
      |x + (m : ℝ)| = |(y + (m : ℝ)) + (x - y)| := by congr 1; ring
      _ ≤ |y + (m : ℝ)| + |x - y| := abs_add_le _ _
      _ = |y + (m : ℝ)| + |y - x| := by rw [abs_sub_comm]
  linarith

theorem periodicFlatBump_eq_translate {a : ℕ} (ha : Odd a)
    {inner outer x : ℝ} (hio : inner < outer) (houter : outer < 1 / 2)
    (n : ℤ) (hx : |x + (n : ℝ)| ≤ 1 / 2) :
    periodicFlatBump a inner outer x = flatBump a inner outer (x + (n : ℝ)) :=
  (periodicFlatBump_eventuallyEq_translate ha hio houter n hx).eq_of_nhds

/-- Periodization preserves the explicit Gevrey amplitude and base. -/
theorem hasGevreyDerivBoundAt_periodicFlatBump {a : ℕ} (ha : Odd a) {η : ℝ}
    (hη : 1 / (a : ℝ) ≤ η) {inner outer : ℝ} (hio : inner < outer)
    (houter : outer < 1 / 2) (x : ℝ) :
    HasGevreyDerivBoundAt (periodicFlatBump a inner outer) x η
      (flatBumpAmplitude a) (flatBumpBase a η inner outer) := by
  obtain ⟨n, hn⟩ := exists_int_shift_abs_le_half x
  have h := HasGevreyDerivBoundAt.comp_affine
    (contDiff_flatBump a inner outer (⊤ : ℕ∞)) 1 (n : ℝ)
    (hasGevreyDerivBoundAt_flatBump ha hη hio (1 * x + (n : ℝ)))
  have hshift : HasGevreyDerivBoundAt
      (fun y ↦ flatBump a inner outer (y + (n : ℝ))) x η
      (flatBumpAmplitude a) (flatBumpBase a η inner outer) := by
    simpa only [one_mul, abs_one] using h
  exact hshift.congr_of_eventuallyEq
    (periodicFlatBump_eventuallyEq_translate ha hio houter n hn)

theorem contDiff_periodicFlatBump {a : ℕ} (ha : Odd a) {inner outer : ℝ}
    (hio : inner < outer) (houter : outer < 1 / 2) :
    ContDiff ℝ ∞ (periodicFlatBump a inner outer) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  exact (hasGevreyDerivBoundAt_periodicFlatBump ha le_rfl hio houter x).smooth

theorem periodicFlatBump_nonneg {a : ℕ} (ha : Odd a) {inner outer : ℝ}
    (hio : inner < outer) (houter : outer < 1 / 2) (x : ℝ) :
    0 ≤ periodicFlatBump a inner outer x := by
  obtain ⟨n, hn⟩ := exists_int_shift_abs_le_half x
  rw [periodicFlatBump_eq_translate ha hio houter n hn]
  exact flatBump_nonneg _ _ _ _

theorem periodicFlatBump_le_one {a : ℕ} (ha : Odd a) {inner outer : ℝ}
    (hio : inner < outer) (houter : outer < 1 / 2) (x : ℝ) :
    periodicFlatBump a inner outer x ≤ 1 := by
  obtain ⟨n, hn⟩ := exists_int_shift_abs_le_half x
  rw [periodicFlatBump_eq_translate ha hio houter n hn]
  exact flatBump_le_one _ _ _ _

theorem periodicFlatBump_eq_one_of_exists_shift {a : ℕ} (ha : Odd a)
    {inner outer x : ℝ} (hio : inner < outer) (houter : outer < 1 / 2)
    (hx : ∃ n : ℤ, |x + (n : ℝ)| ≤ inner) : periodicFlatBump a inner outer x = 1 := by
  obtain ⟨n, hn⟩ := hx
  rw [periodicFlatBump_eq_translate ha hio houter n (hn.trans (hio.trans houter).le)]
  exact flatBump_one_of_mem_inner ha hio (abs_le.mp hn)

theorem periodicFlatBump_eq_zero_of_forall_shift {a : ℕ} (ha : Odd a)
    {inner outer x : ℝ} (hio : inner < outer)
    (hx : ∀ n : ℤ, outer ≤ |x + (n : ℝ)|) : periodicFlatBump a inner outer x = 0 := by
  unfold periodicFlatBump
  have h : (fun n : ℤ ↦ flatBump a inner outer (x + (n : ℝ))) = fun _ ↦ (0 : ℝ) :=
    funext (fun n ↦ flatBump_zero_of_outer_le_abs ha hio (hx n))
  rw [h, tsum_zero]

/-- A periodic cutoff with inner radius `α/2` and outer radius `3*α/4`. -/
def gevreyPeriodicBump (η α : ℝ) : ℝ → ℝ :=
  periodicFlatBump (cutoffSteepness η) (α / 2) (3 * α / 4)

/-- Explicit amplitude for the periodic cutoff. -/
def gevreyPeriodicBumpAmplitude (η : ℝ) : ℝ := flatBumpAmplitude (cutoffSteepness η)

/-- Explicit derivative base for the periodic cutoff at radius `α`. -/
def gevreyPeriodicBumpBase (η α : ℝ) : ℝ :=
  8 * flatTransitionBase (cutoffSteepness η) η / α

theorem gevreyPeriodicBumpAmplitude_pos (η : ℝ) : 0 < gevreyPeriodicBumpAmplitude η :=
  flatBumpAmplitude_pos _

theorem gevreyPeriodicBumpBase_pos (η : ℝ) {α : ℝ} (hα : 0 < α) :
    0 < gevreyPeriodicBumpBase η α := by
  exact div_pos (mul_pos (by norm_num) (flatTransitionBase_pos _ _)) hα

theorem gevreyPeriodicBump_periodic (η α : ℝ) :
    Function.Periodic (gevreyPeriodicBump η α) 1 := periodicFlatBump_periodic _ _ _

theorem hasGevreyDerivBoundAt_gevreyPeriodicBump {η α : ℝ} (hη : 0 < η)
    (hα : 0 < α) (hαhalf : α < 1 / 2) (x : ℝ) :
    HasGevreyDerivBoundAt (gevreyPeriodicBump η α) x η
      (gevreyPeriodicBumpAmplitude η) (gevreyPeriodicBumpBase η α) := by
  have h := hasGevreyDerivBoundAt_periodicFlatBump (cutoffSteepness_odd η)
    (inv_cutoffSteepness_le hη) (by linarith : α / 2 < 3 * α / 4)
    (by linarith : 3 * α / 4 < 1 / 2) x
  change HasGevreyDerivBoundAt
    (periodicFlatBump (cutoffSteepness η) (α / 2) (3 * α / 4)) x η
    (flatBumpAmplitude (cutoffSteepness η)) _
  convert h using 1
  unfold gevreyPeriodicBumpBase flatBumpBase
  field_simp
  ring

theorem contDiff_gevreyPeriodicBump {η α : ℝ} (hη : 0 < η)
    (hα : 0 < α) (hαhalf : α < 1 / 2) : ContDiff ℝ ∞ (gevreyPeriodicBump η α) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  exact (hasGevreyDerivBoundAt_gevreyPeriodicBump hη hα hαhalf x).smooth

theorem gevreyPeriodicBump_eq_one {η α x : ℝ} (hα : 0 < α) (hαhalf : α < 1 / 2)
    (hx : ∃ n : ℤ, |x + (n : ℝ)| ≤ α / 2) : gevreyPeriodicBump η α x = 1 :=
  periodicFlatBump_eq_one_of_exists_shift (cutoffSteepness_odd η)
    (by linarith) (by linarith) hx

theorem gevreyPeriodicBump_eq_zero {η α x : ℝ} (hα : 0 < α)
    (hx : ∀ n : ℤ, 3 * α / 4 ≤ |x + (n : ℝ)|) : gevreyPeriodicBump η α x = 0 :=
  periodicFlatBump_eq_zero_of_forall_shift (cutoffSteepness_odd η) (by linarith) hx

theorem gevreyPeriodicBump_mem_Icc {η α : ℝ} (hα : 0 < α) (hαhalf : α < 1 / 2)
    (x : ℝ) : gevreyPeriodicBump η α x ∈ Set.Icc (0 : ℝ) 1 := by
  exact ⟨periodicFlatBump_nonneg (cutoffSteepness_odd η) (by linarith) (by linarith) x,
    periodicFlatBump_le_one (cutoffSteepness_odd η) (by linarith) (by linarith) x⟩

/-- The periodic cutoff descended to the unit additive circle. -/
def circleGevreyBump (η α : ℝ) : UnitAddCircle → ℝ :=
  (gevreyPeriodicBump_periodic η α).lift

@[simp] theorem circleGevreyBump_coe (η α x : ℝ) :
    circleGevreyBump η α (x : UnitAddCircle) = gevreyPeriodicBump η α x :=
  Function.Periodic.lift_coe _ _

theorem continuous_circleGevreyBump {η α : ℝ} (hη : 0 < η)
    (hα : 0 < α) (hαhalf : α < 1 / 2) : Continuous (circleGevreyBump η α) := by
  apply continuous_coinduced_dom.mpr
  change Continuous (gevreyPeriodicBump η α)
  exact (contDiff_gevreyPeriodicBump hη hα hαhalf).continuous

end OptimalConvergenceRates.StretchedExponentialConvergence
