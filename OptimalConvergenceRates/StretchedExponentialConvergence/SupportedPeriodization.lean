import OptimalConvergenceRates.StretchedExponentialConvergence.PeriodicCutoff
import OptimalConvergenceRates.StretchedExponentialConvergence.Conditioning
import Mathlib.Topology.Constructions

/-!
# Periodization of supported local factors

A function supported in a coordinate box of radius less than one half has at most
one active integer translate locally. Periodization therefore preserves smoothness
and quantitative derivative bounds without a lattice-count multiplier.
-/

noncomputable section

open scoped ContDiff Topology

namespace OptimalConvergenceRates.StretchedExponentialConvergence

/-- Translation of real coordinate space by an integer vector. -/
def integerTranslate {n : ℕ} (m : Fin n → ℤ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ x i + (m i : ℝ)

theorem contDiff_integerTranslate {n : ℕ} (m : Fin n → ℤ) :
    ContDiff ℝ ∞ (integerTranslate m) := contDiff_id.add contDiff_const

/-- Integer periodization of a supported local function. -/
def latticePeriodization {n : ℕ} (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑' m : Fin n → ℤ, g (integerTranslate m x)

theorem exists_centered_integerTranslate {n : ℕ} (x : Fin n → ℝ) :
    ∃ m : Fin n → ℤ, ∀ i, |integerTranslate m x i| ≤ 1 / 2 := by
  choose m hm using (fun i ↦ exists_int_shift_abs_le_half (x i))
  exact ⟨m, hm⟩

/-- Near any centered representative, all other translates vanish. -/
theorem latticePeriodization_eventuallyEq_translate {n : ℕ}
    {g : (Fin n → ℝ) → ℝ} {outer : ℝ} (houter : outer < 1 / 2)
    (hzero : ∀ y, (∃ i, outer ≤ |y i|) → g y = 0)
    (x : Fin n → ℝ) (m : Fin n → ℤ)
    (hm : ∀ i, |integerTranslate m x i| ≤ 1 / 2) :
    latticePeriodization g =ᶠ[𝓝 x] (fun y ↦ g (integerTranslate m y)) := by
  have hnear : ∀ᶠ y in 𝓝 x, ‖y - x‖ < 1 / 2 - outer := by
    have hb : ∀ᶠ y in 𝓝 x, y ∈ Metric.ball x (1 / 2 - outer) :=
      Metric.ball_mem_nhds x (sub_pos.mpr houter)
    filter_upwards [hb] with y hy
    simpa only [Metric.mem_ball, dist_eq_norm] using hy
  filter_upwards [hnear] with y hy
  unfold latticePeriodization
  apply tsum_eq_single m
  intro m' hm'
  have hne : ∃ i, m' i ≠ m i := by
    by_contra h
    push Not at h
    exact hm' (funext h)
  obtain ⟨i, hi⟩ := hne
  apply hzero
  refine ⟨i, ?_⟩
  have hsep := half_le_abs_other_int_shift (hm i) hi
  have hnorm : |y i - x i| ≤ ‖y - x‖ := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (y - x) i
  have hcoord : |y i - x i| < 1 / 2 - outer := hnorm.trans_lt hy
  have htri : |x i + (m' i : ℝ)| ≤ |y i + (m' i : ℝ)| + |y i - x i| := by
    calc
      |x i + (m' i : ℝ)| = |(y i + (m' i : ℝ)) + (x i - y i)| := by
        congr 1
        ring
      _ ≤ |y i + (m' i : ℝ)| + |x i - y i| := abs_add_le _ _
      _ = _ := by rw [abs_sub_comm]
  change outer ≤ |y i + (m' i : ℝ)|
  linarith

theorem latticePeriodization_eq_translate {n : ℕ}
    {g : (Fin n → ℝ) → ℝ} {outer : ℝ} (houter : outer < 1 / 2)
    (hzero : ∀ y, (∃ i, outer ≤ |y i|) → g y = 0)
    (x : Fin n → ℝ) (m : Fin n → ℤ)
    (hm : ∀ i, |integerTranslate m x i| ≤ 1 / 2) :
    latticePeriodization g x = g (integerTranslate m x) :=
  (latticePeriodization_eventuallyEq_translate houter hzero x m hm).eq_of_nhds

theorem contDiff_latticePeriodization {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    {outer : ℝ} (houter : outer < 1 / 2)
    (hzero : ∀ y, (∃ i, outer ≤ |y i|) → g y = 0) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (latticePeriodization g) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  obtain ⟨m, hm⟩ := exists_centered_integerTranslate x
  exact ((hg.comp (contDiff_integerTranslate m)).contDiffAt).congr_of_eventuallyEq
    (latticePeriodization_eventuallyEq_translate houter hzero x m hm)

/-- Periodization is invariant under every integer-vector translation. -/
theorem latticePeriodization_integerTranslate {n : ℕ}
    (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (k : Fin n → ℤ) :
    latticePeriodization g (integerTranslate k x) = latticePeriodization g x := by
  unfold latticePeriodization
  have heq (m : Fin n → ℤ) :
      integerTranslate m (integerTranslate k x) = integerTranslate (m + k) x := by
    ext i
    simp only [integerTranslate, Pi.add_apply, Int.cast_add]
    ring
  simp_rw [heq]
  exact (Equiv.addRight k).tsum_eq (fun m ↦ g (integerTranslate m x))

/-- Coordinate-slice Gevrey estimates pass unchanged through periodization. -/
theorem hasGevreyDerivBoundAt_latticePeriodization {n : ℕ}
    {g : (Fin n → ℝ) → ℝ} {outer η C B : ℝ} (houter : outer < 1 / 2)
    (hzero : ∀ y, (∃ i, outer ≤ |y i|) → g y = 0)
    (hg : ∀ y j t, HasGevreyDerivBoundAt (fun v ↦ g (Function.update y j v)) t η C B)
    (y : Fin n → ℝ) (j : Fin n) (t : ℝ) :
    HasGevreyDerivBoundAt (fun v ↦ latticePeriodization g (Function.update y j v))
      t η C B := by
  obtain ⟨m, hm⟩ := exists_centered_integerTranslate (Function.update y j t)
  have heq := (latticePeriodization_eventuallyEq_translate houter hzero
    (Function.update y j t) m hm).comp_tendsto
      (contDiff_update (𝕜 := ℝ) ∞ y j).continuous.continuousAt
  have hfun : (fun v ↦ g (integerTranslate m (Function.update y j v))) =
      fun v ↦ g (Function.update (integerTranslate m y) j (v + (m j : ℝ))) := by
    funext v
    congr 1
    ext i
    by_cases hi : i = j <;> simp [integerTranslate, hi, Function.update_of_ne]
  have hsmooth : ContDiff ℝ ∞ (fun v ↦ g (Function.update (integerTranslate m y) j v)) :=
    contDiff_iff_contDiffAt.mpr (fun v ↦ (hg _ j v).smooth)
  have h := HasGevreyDerivBoundAt.comp_affine hsmooth 1 (m j : ℝ)
    (hg (integerTranslate m y) j (1 * t + (m j : ℝ)))
  have h' : HasGevreyDerivBoundAt
      (fun v ↦ g (Function.update (integerTranslate m y) j (v + (m j : ℝ))))
      t η C B := by simpa only [one_mul, abs_one] using h
  rw [← hfun] at h'
  exact h'.congr_of_eventuallyEq heq

/-- Equal torus points have representatives differing by an integer vector. -/
theorem exists_integerTranslate_of_torus_eq {n : ℕ} {x y : Fin n → ℝ}
    (hxy : (fun i ↦ (x i : UnitAddCircle)) = fun i ↦ (y i : UnitAddCircle)) :
    ∃ m : Fin n → ℤ, x = integerTranslate m y := by
  have hzero (i : Fin n) : ((x i - y i : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, congrFun hxy i, sub_self]
  have hex (i : Fin n) : ∃ m : ℤ, (m : ℝ) = x i - y i := by
    simpa using ((AddCircle.coe_eq_zero_iff (1 : ℝ)).mp (hzero i))
  choose m hm using hex
  refine ⟨m, funext (fun i ↦ ?_)⟩
  change x i = y i + (m i : ℝ)
  linarith [hm i]

theorem latticePeriodization_eq_of_torus_eq {n : ℕ} (g : (Fin n → ℝ) → ℝ)
    {x y : Fin n → ℝ}
    (hxy : (fun i ↦ (x i : UnitAddCircle)) = fun i ↦ (y i : UnitAddCircle)) :
    latticePeriodization g x = latticePeriodization g y := by
  obtain ⟨m, rfl⟩ := exists_integerTranslate_of_torus_eq hxy
  exact latticePeriodization_integerTranslate g y m

/-- A representative used only to define a quotient-invariant periodization. -/
def torusRepresentative {n : ℕ} (z : UnitAddTorus (Fin n)) : Fin n → ℝ :=
  Classical.choose (exists_real_torus_representative z)

theorem torusRepresentative_coe {n : ℕ} (z : UnitAddTorus (Fin n)) :
    (fun i ↦ (torusRepresentative z i : UnitAddCircle)) = z :=
  Classical.choose_spec (exists_real_torus_representative z)

/-- Periodization descended to the product torus. -/
def torusPeriodization {n : ℕ} (g : (Fin n → ℝ) → ℝ) (z : UnitAddTorus (Fin n)) : ℝ :=
  latticePeriodization g (torusRepresentative z)

@[simp] theorem torusPeriodization_coe {n : ℕ} (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    torusPeriodization g (fun i ↦ (x i : UnitAddCircle)) = latticePeriodization g x :=
  latticePeriodization_eq_of_torus_eq g (torusRepresentative_coe _)

/-- The product of the real-to-circle quotient maps is an open quotient map. -/
theorem isOpenQuotientMap_realToTorus (n : ℕ) :
    IsOpenQuotientMap (fun y : Fin n → ℝ ↦ fun i ↦ (y i : UnitAddCircle)) :=
  IsOpenQuotientMap.piMap (fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk)

theorem continuous_torusPeriodization {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    {outer : ℝ} (houter : outer < 1 / 2)
    (hzero : ∀ y, (∃ i, outer ≤ |y i|) → g y = 0) (hg : ContDiff ℝ ∞ g) :
    Continuous (torusPeriodization g) := by
  apply (isOpenQuotientMap_realToTorus n).isQuotientMap.continuous_iff.mpr
  simpa only [Function.comp_def, torusPeriodization_coe] using
    (contDiff_latticePeriodization houter hzero hg).continuous

theorem contDiff_torusPeriodization_realLift {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    {outer : ℝ} (houter : outer < 1 / 2)
    (hzero : ∀ y, (∃ i, outer ≤ |y i|) → g y = 0) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x : Fin n → ℝ ↦
      torusPeriodization g (fun i ↦ (x i : UnitAddCircle))) := by
  simpa only [torusPeriodization_coe] using contDiff_latticePeriodization houter hzero hg

end OptimalConvergenceRates.StretchedExponentialConvergence
