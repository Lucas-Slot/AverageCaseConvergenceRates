import OptimalConvergenceRates.StretchedExponentialConvergence.MultivariateCutoff
import OptimalConvergenceRates.StretchedExponentialConvergence.ExteriorFactor

/-!
# A global exterior cutoff and square-root factor

Disjoint local partitions give one exterior cutoff. Its square-root factor is smooth
globally and uses the gap only where the exterior cutoff is not locally zero.
-/

noncomputable section

open Finset Metric
open scoped ContDiff Topology

namespace OptimalConvergenceRates.StretchedExponentialConvergence

variable {n : ℕ}

/-- The exterior component of the finite partition of squares. -/
def globalExteriorCutoff (η α : ℝ) (Z : Finset (UnitAddTorus (Fin n)))
    (y : UnitAddTorus (Fin n)) : ℝ :=
  1 + ∑ z ∈ Z, (torusExteriorCutoff η α z y - 1)

theorem continuous_globalExteriorCutoff {η α : ℝ} (hη : 0 < η) (hα : 0 < α)
    (hαhalf : α < 1 / 2) (Z : Finset (UnitAddTorus (Fin n))) :
    Continuous (globalExteriorCutoff η α Z) := by
  apply continuous_const.add
  apply continuous_finsetSum
  intro z hz
  exact (contDiff_partitionExterior.continuous.comp
    (continuous_torusCutoff hη hα hαhalf z)).sub continuous_const

theorem contDiff_realGlobalExteriorCutoff {η α : ℝ} (hη : 0 < η) (hα : 0 < α)
    (hαhalf : α < 1 / 2) (Z : Finset (UnitAddTorus (Fin n))) :
    ContDiff ℝ ∞ (fun y : Fin n → ℝ ↦
      globalExteriorCutoff η α Z (fun i ↦ (y i : UnitAddCircle))) := by
  apply contDiff_const.add
  apply ContDiff.sum
  intro z hz
  exact (contDiff_realTorusExteriorCutoff hη hα hαhalf z).sub contDiff_const

theorem globalExteriorCutoff_partition {η α : ℝ} (hα : 0 < α)
    (Z : Finset (UnitAddTorus (Fin n)))
    (hd : (Z : Set (UnitAddTorus (Fin n))).PairwiseDisjoint (fun z ↦ ball z α))
    (y : UnitAddTorus (Fin n)) :
    globalExteriorCutoff η α Z y ^ 2 + ∑ z ∈ Z, torusLocalCutoff η α z y ^ 2 = 1 := by
  apply disjoint_partition_of_squares Z
  · intro z hz
    exact torusLocalCutoff_sq_add_torusExteriorCutoff_sq η α z y
  · intro z hz w hw hza hwa
    exact torusExteriorCutoff_at_most_one_active hα Z hd y hz hw hza hwa

theorem globalExteriorCutoff_eq_zero_of_mem_inner {η α : ℝ} (hα : 0 < α)
    (hαhalf : α < 1 / 2) (Z : Finset (UnitAddTorus (Fin n)))
    (hd : (Z : Set (UnitAddTorus (Fin n))).PairwiseDisjoint (fun z ↦ ball z α))
    {z y : UnitAddTorus (Fin n)} (hz : z ∈ Z) (hy : y ∈ ball z (α / 2)) :
    globalExteriorCutoff η α Z y = 0 := by
  classical
  have hz0 : torusExteriorCutoff η α z y = 0 :=
    (torusExteriorCutoff_eventuallyEq_zero_of_mem_ball hα hαhalf hy).eq_of_nhds
  have hother (w : UnitAddTorus (Fin n)) (hw : w ∈ Z) (hwz : w ≠ z) :
      torusExteriorCutoff η α w y = 1 := by
    by_contra hwa
    exact hwz (torusExteriorCutoff_at_most_one_active hα Z hd y hw hz hwa
      (by rw [hz0]; norm_num))
  unfold globalExteriorCutoff
  rw [Finset.sum_eq_single z]
  · simp only [hz0, zero_sub, add_neg_cancel]
  · intro w hw hwz
    rw [hother w hw hwz, sub_self]
  · exact fun h ↦ (h hz).elim

theorem globalExteriorCutoff_eventuallyEq_zero_of_mem_inner {η α : ℝ} (hα : 0 < α)
    (hαhalf : α < 1 / 2) (Z : Finset (UnitAddTorus (Fin n)))
    (hd : (Z : Set (UnitAddTorus (Fin n))).PairwiseDisjoint (fun z ↦ ball z α))
    {z y : UnitAddTorus (Fin n)} (hz : z ∈ Z) (hy : y ∈ ball z (α / 2)) :
    globalExteriorCutoff η α Z =ᶠ[𝓝 y] fun _ ↦ 0 := by
  filter_upwards [isOpen_ball.mem_nhds hy] with w hw
  exact globalExteriorCutoff_eq_zero_of_mem_inner hα hαhalf Z hd hz hw

/-- A gap outside the inner balls applies wherever the exterior cutoff is nonzero. -/
theorem gap_of_globalExteriorCutoff_ne_zero
    {Z : Finset (UnitAddTorus (Fin n))} {η α β : ℝ}
    {h : UnitAddTorus (Fin n) → ℝ}
    (hd : (Z : Set (UnitAddTorus (Fin n))).PairwiseDisjoint (fun z ↦ ball z α))
    (hgap : ∀ y, (∀ z ∈ Z, y ∉ ball z (α / 2)) → β ≤ h y)
    (hα : 0 < α) (hαhalf : α < 1 / 2)
    (y : UnitAddTorus (Fin n)) (hy : globalExteriorCutoff η α Z y ≠ 0) :
    β ≤ h y := by
  apply hgap y
  intro z hz hyz
  exact hy (globalExteriorCutoff_eq_zero_of_mem_inner hα hαhalf Z hd hz hyz)

theorem ConditionedMinimizers.gap_of_globalExteriorCutoff_ne_zero
    {p : MvPolynomial (Fin n) ℝ} {Z : Finset (UnitAddTorus (Fin n))} {η α β lam : ℝ}
    (hZ : ConditionedMinimizers p Z α β lam) (hα : 0 < α) (hαhalf : α < 1 / 2)
    (y : UnitAddTorus (Fin n)) (hy : globalExteriorCutoff η α Z y ≠ 0) :
    β ≤ centeredCosineLift p y :=
  StretchedExponentialConvergence.gap_of_globalExteriorCutoff_ne_zero
    hZ.disjoint hZ.gap hα hαhalf y hy

/-- A common derivative base for the normalized local and global exterior cutoffs. -/
def globalCutoffBase (η α : ℝ) : ℝ :=
  partitionBase η (gevreyPeriodicBumpAmplitude η) (gevreyPeriodicBumpBase η α)

theorem globalCutoffBase_pos (η : ℝ) {α : ℝ} (hα : 0 < α) :
    0 < globalCutoffBase η α := by
  unfold globalCutoffBase partitionBase
  exact mul_pos (by norm_num)
    ((gevreyPeriodicBumpBase_pos η hα).trans_le (le_max_left _ _))

/-- The finite-sum amplitude before using geometric packing. -/
def globalCutoffAmplitude (η : ℝ) (Z : Finset (UnitAddTorus (Fin n))) : ℝ :=
  1 + (Z.card : ℝ) * (partitionAmplitude (gevreyPeriodicBumpAmplitude η) + 1)

theorem globalCutoffAmplitude_pos (η : ℝ) (Z : Finset (UnitAddTorus (Fin n))) :
    0 < globalCutoffAmplitude η Z := by
  have h := partitionAmplitude_pos (gevreyPeriodicBumpAmplitude_pos η).le
  unfold globalCutoffAmplitude
  positivity

theorem hasGevreyDerivBoundAt_globalExteriorCutoff_update {η α : ℝ} (hη : 0 < η)
    (hα : 0 < α) (hαhalf : α < 1 / 2) (Z : Finset (UnitAddTorus (Fin n)))
    (y : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    HasGevreyDerivBoundAt (fun u ↦
      globalExteriorCutoff η α Z (fun j ↦ (Function.update y i u j : UnitAddCircle))) t η
      (globalCutoffAmplitude η Z) (globalCutoffBase η α) := by
  have hB := (globalCutoffBase_pos η hα).le
  have hone : HasGevreyDerivBoundAt (fun _ : ℝ ↦ (1 : ℝ)) t η 1
      (globalCutoffBase η α) := by
    simpa using HasGevreyDerivBoundAt.const 1 t η (globalCutoffBase η α) hB
  have hminus : HasGevreyDerivBoundAt (fun _ : ℝ ↦ (-1 : ℝ)) t η 1
      (globalCutoffBase η α) := by
    simpa using HasGevreyDerivBoundAt.const (-1) t η (globalCutoffBase η α) hB
  have hsum := HasGevreyDerivBoundAt.finset_sum Z (fun z hz ↦
    ((hasGevreyDerivBoundAt_normalizedTorusCutoff_update hη hα hαhalf z y i t).2).add
      hminus)
  have h := hone.add hsum
  change HasGevreyDerivBoundAt (fun u ↦ 1 +
    ∑ z ∈ Z, (torusExteriorCutoff η α z
      (fun j ↦ (Function.update y i u j : UnitAddCircle)) - 1)) t η _ _
  simpa only [globalCutoffAmplitude, sub_eq_add_neg, Finset.sum_const, nsmul_eq_mul] using h

/-- Packing gives a parameter-only amplitude for the global exterior cutoff. -/
def globalCutoffUniformAmplitude (n : ℕ) (η α : ℝ) : ℝ :=
  1 + (partitionAmplitude (gevreyPeriodicBumpAmplitude η) + 1) / (2 * α) ^ n

theorem globalCutoffAmplitude_le_uniform {η α : ℝ} (hα : 0 < α)
    (hαhalf : α < 1 / 2) (Z : Finset (UnitAddTorus (Fin n)))
    (hd : (Z : Set (UnitAddTorus (Fin n))).PairwiseDisjoint (fun z ↦ ball z α)) :
    globalCutoffAmplitude η Z ≤ globalCutoffUniformAmplitude n η α := by
  have hden : 0 < (2 * α) ^ n := pow_pos (by positivity) _
  have hcard : (Z.card : ℝ) ≤ 1 / (2 * α) ^ n :=
    (le_div_iff₀ hden).mpr (torus_disjoint_balls_card_mul_le_one Z hα hαhalf hd)
  have hC := partitionAmplitude_pos (gevreyPeriodicBumpAmplitude_pos η).le
  unfold globalCutoffAmplitude globalCutoffUniformAmplitude
  calc
    1 + (Z.card : ℝ) * (partitionAmplitude (gevreyPeriodicBumpAmplitude η) + 1) ≤
        1 + (1 / (2 * α) ^ n) *
          (partitionAmplitude (gevreyPeriodicBumpAmplitude η) + 1) :=
      add_le_add_right (mul_le_mul_of_nonneg_right hcard (by positivity)) _
    _ = _ := by ring

theorem globalCutoffUniformAmplitude_pos (n : ℕ) (η : ℝ) {α : ℝ} (hα : 0 < α) :
    0 < globalCutoffUniformAmplitude n η α := by
  have hC := partitionAmplitude_pos (gevreyPeriodicBumpAmplitude_pos η).le
  unfold globalCutoffUniformAmplitude
  positivity

theorem hasGevreyDerivBoundAt_globalExteriorCutoff_update_uniform {η α : ℝ} (hη : 0 < η)
    (hα : 0 < α) (hαhalf : α < 1 / 2) (Z : Finset (UnitAddTorus (Fin n)))
    (hd : (Z : Set (UnitAddTorus (Fin n))).PairwiseDisjoint (fun z ↦ ball z α))
    (y : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    HasGevreyDerivBoundAt (fun u ↦
      globalExteriorCutoff η α Z (fun j ↦ (Function.update y i u j : UnitAddCircle))) t η
      (globalCutoffUniformAmplitude n η α) (globalCutoffBase η α) :=
  (hasGevreyDerivBoundAt_globalExteriorCutoff_update hη hα hαhalf Z y i t).mono_amplitude
    (globalCutoffAmplitude_le_uniform hα hαhalf Z hd) (globalCutoffBase_pos η hα).le

/-- The exterior factor in the global sum of squares. -/
def torusExteriorFactor (p : MvPolynomial (Fin n) ℝ) (η α β : ℝ)
    (Z : Finset (UnitAddTorus (Fin n))) : UnitAddTorus (Fin n) → ℝ :=
  exteriorSquareFactor β (globalExteriorCutoff η α Z) (centeredCosineLift p)

theorem continuous_torusExteriorFactor (p : MvPolynomial (Fin n) ℝ)
    {η α β : ℝ} (hη : 0 < η) (hα : 0 < α) (hαhalf : α < 1 / 2) (hβ : 0 < β)
    (Z : Finset (UnitAddTorus (Fin n))) : Continuous (torusExteriorFactor p η α β Z) :=
  (continuous_globalExteriorCutoff hη hα hαhalf Z).mul
    ((contDiff_safeSqrt_infty (by positivity : 0 < β / 4)).continuous.comp
      (continuous_centeredCosineLift p))

theorem contDiff_realTorusExteriorFactor (p : MvPolynomial (Fin n) ℝ)
    {η α β : ℝ} (hη : 0 < η) (hα : 0 < α) (hαhalf : α < 1 / 2) (hβ : 0 < β)
    (Z : Finset (UnitAddTorus (Fin n))) :
    ContDiff ℝ ∞ (fun y : Fin n → ℝ ↦
      torusExteriorFactor p η α β Z (fun i ↦ (y i : UnitAddCircle))) := by
  apply contDiff_exteriorSquareFactor hβ
    (contDiff_realGlobalExteriorCutoff hη hα hαhalf Z)
  simpa only [centeredCosineLift, cosineLift_coe] using
    (contDiff_periodicCosineLift p ∞).sub contDiff_const

/-- The square identity needs the exterior gap and disjointness, regardless of center values. -/
theorem torusExteriorFactor_sq_of_gap
    {p : MvPolynomial (Fin n) ℝ} {Z : Finset (UnitAddTorus (Fin n))} {η α β : ℝ}
    (hd : (Z : Set (UnitAddTorus (Fin n))).PairwiseDisjoint (fun z ↦ ball z α))
    (hgap : ∀ y, (∀ z ∈ Z, y ∉ ball z (α / 2)) → β ≤ centeredCosineLift p y)
    (hα : 0 < α) (hαhalf : α < 1 / 2) (hβ : 0 < β)
    (y : UnitAddTorus (Fin n)) :
    torusExteriorFactor p η α β Z y ^ 2 =
      globalExteriorCutoff η α Z y ^ 2 * centeredCosineLift p y :=
  exteriorSquareFactor_sq hβ _ _ y
    (gap_of_globalExteriorCutoff_ne_zero hd hgap hα hαhalf y)

theorem ConditionedMinimizers.torusExteriorFactor_sq
    {p : MvPolynomial (Fin n) ℝ} {Z : Finset (UnitAddTorus (Fin n))} {η α β lam : ℝ}
    (hZ : ConditionedMinimizers p Z α β lam) (hα : 0 < α) (hαhalf : α < 1 / 2)
    (hβ : 0 < β) (y : UnitAddTorus (Fin n)) :
    torusExteriorFactor p η α β Z y ^ 2 =
      globalExteriorCutoff η α Z y ^ 2 * centeredCosineLift p y :=
  torusExteriorFactor_sq_of_gap hZ.disjoint hZ.gap hα hαhalf hβ y

theorem continuous_torusCoordinateLine (y : Fin n → ℝ) (i : Fin n) :
    Continuous (fun u : ℝ ↦ fun j ↦ (Function.update y i u j : UnitAddCircle)) := by
  classical
  apply continuous_pi
  intro j
  by_cases hji : j = i
  · subst j
    simpa only [Function.update_self] using
      (QuotientAddGroup.isOpenQuotientMap_mk.continuous :
        Continuous (fun u : ℝ ↦ (u : UnitAddCircle)))
  · simpa only [Function.update_of_ne hji] using
      (continuous_const : Continuous (fun _ : ℝ ↦ (y j : UnitAddCircle)))

/-- The exterior factor either lies in the gap region or vanishes on a neighborhood. -/
theorem gap_or_globalExteriorCutoff_locally_zero
    {Z : Finset (UnitAddTorus (Fin n))} {η α β : ℝ}
    {h : UnitAddTorus (Fin n) → ℝ}
    (hd : (Z : Set (UnitAddTorus (Fin n))).PairwiseDisjoint (fun z ↦ ball z α))
    (hgap : ∀ y, (∀ z ∈ Z, y ∉ ball z (α / 2)) → β ≤ h y)
    (hα : 0 < α) (hαhalf : α < 1 / 2)
    (y : UnitAddTorus (Fin n)) :
    β ≤ h y ∨ globalExteriorCutoff η α Z =ᶠ[𝓝 y] (fun _ ↦ 0) := by
  by_cases hi : ∃ z ∈ Z, y ∈ ball z (α / 2)
  · obtain ⟨z, hz, hy⟩ := hi
    exact Or.inr (globalExteriorCutoff_eventuallyEq_zero_of_mem_inner
      hα hαhalf Z hd hz hy)
  · exact Or.inl (hgap y (fun z hz hy ↦ hi ⟨z, hz, hy⟩))

theorem ConditionedMinimizers.gap_or_globalExteriorCutoff_locally_zero
    {p : MvPolynomial (Fin n) ℝ} {Z : Finset (UnitAddTorus (Fin n))} {η α β lam : ℝ}
    (hZ : ConditionedMinimizers p Z α β lam) (hα : 0 < α) (hαhalf : α < 1 / 2)
    (y : UnitAddTorus (Fin n)) :
    β ≤ centeredCosineLift p y ∨ globalExteriorCutoff η α Z =ᶠ[𝓝 y] (fun _ ↦ 0) :=
  StretchedExponentialConvergence.gap_or_globalExteriorCutoff_locally_zero
    hZ.disjoint hZ.gap hα hαhalf y

/-- Exterior-factor budgets apply to arbitrary disjoint centers with the stated exterior gap. -/
theorem hasGevreyDerivBoundAt_torusExteriorFactor_update_of_gap
    {p : MvPolynomial (Fin n) ℝ} {Z : Finset (UnitAddTorus (Fin n))}
    {η α β U Bh : ℝ}
    (hd : (Z : Set (UnitAddTorus (Fin n))).PairwiseDisjoint (fun z ↦ ball z α))
    (hgap : ∀ y, (∀ z ∈ Z, y ∉ ball z (α / 2)) → β ≤ centeredCosineLift p y)
    (hη : 0 < η) (hα : 0 < α) (hαhalf : α < 1 / 2) (hβ : 0 < β)
    (hU : 0 ≤ U) (hBh : 0 ≤ Bh) (y : Fin n → ℝ) (i : Fin n) (t : ℝ)
    (hh : HasGevreyDerivBoundAt (fun u ↦
      centeredCosineLift p (fun j ↦ (Function.update y i u j : UnitAddCircle))) t η U Bh) :
    HasGevreyDerivBoundAt (fun u ↦
      torusExteriorFactor p η α β Z
        (fun j ↦ (Function.update y i u j : UnitAddCircle))) t η
      (globalCutoffUniformAmplitude n η α * Real.sqrt U)
      (exteriorFactorBase η β U Bh (globalCutoffBase η α)) := by
  apply hasGevreyDerivBoundAt_exteriorSquareFactor
    (hasGevreyDerivBoundAt_globalExteriorCutoff_update_uniform
      hη hα hαhalf Z hd y i t) hh hη.le hβ hU
    (globalCutoffUniformAmplitude_pos n η hα).le hBh (globalCutoffBase_pos η hα).le
  rcases gap_or_globalExteriorCutoff_locally_zero (η := η) hd hgap hα hαhalf
    (fun j ↦ (Function.update y i t j : UnitAddCircle)) with hgap | hzero
  · exact Or.inl hgap
  · exact Or.inr (hzero.comp_tendsto (continuous_torusCoordinateLine y i).continuousAt)

/-- Parameter-only budgets for the exterior factor, given the scalar polynomial budget. -/
theorem ConditionedMinimizers.hasGevreyDerivBoundAt_torusExteriorFactor_update
    {p : MvPolynomial (Fin n) ℝ} {Z : Finset (UnitAddTorus (Fin n))}
    {η α β lam U Bh : ℝ} (hZ : ConditionedMinimizers p Z α β lam)
    (hη : 0 < η) (hα : 0 < α) (hαhalf : α < 1 / 2) (hβ : 0 < β)
    (hU : 0 ≤ U) (hBh : 0 ≤ Bh) (y : Fin n → ℝ) (i : Fin n) (t : ℝ)
    (hh : HasGevreyDerivBoundAt (fun u ↦
      centeredCosineLift p (fun j ↦ (Function.update y i u j : UnitAddCircle))) t η U Bh) :
    HasGevreyDerivBoundAt (fun u ↦
      torusExteriorFactor p η α β Z
        (fun j ↦ (Function.update y i u j : UnitAddCircle))) t η
      (globalCutoffUniformAmplitude n η α * Real.sqrt U)
      (exteriorFactorBase η β U Bh (globalCutoffBase η α)) :=
  hasGevreyDerivBoundAt_torusExteriorFactor_update_of_gap hZ.disjoint hZ.gap
    hη hα hαhalf hβ hU hBh y i t hh

end OptimalConvergenceRates.StretchedExponentialConvergence
