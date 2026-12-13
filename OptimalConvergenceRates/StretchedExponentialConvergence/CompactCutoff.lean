import OptimalConvergenceRates.StretchedExponentialConvergence.MultivariateCutoff

/-!
# Compact real cutoffs for local factors

The compact cutoff agrees with the torus cutoff on the centered fundamental cube.
Its coordinate derivative bounds have the same constants as the periodic cutoff.
-/

noncomputable section

open Finset
open scoped ContDiff Topology

namespace OptimalConvergenceRates.StretchedExponentialConvergence

variable {n : ℕ}

/-- The compact product before normalization. -/
def compactProductCutoff (η α : ℝ) (v : Fin n → ℝ) : ℝ :=
  ∏ i, flatBump (cutoffSteepness η) (α / 2) (3 * α / 4) (v i)

/-- The compact local member of the partition of squares. -/
def compactLocalCutoff (η α : ℝ) (v : Fin n → ℝ) : ℝ :=
  partitionLocal (compactProductCutoff η α v)

theorem contDiff_compactProductCutoff (η α : ℝ) :
    ContDiff ℝ ∞ (compactProductCutoff (n := n) η α) := by
  apply contDiff_prod
  intro i hi
  exact (contDiff_flatBump _ _ _ (⊤ : ℕ∞)).comp (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i)

theorem contDiff_compactLocalCutoff (η α : ℝ) :
    ContDiff ℝ ∞ (compactLocalCutoff (n := n) η α) :=
  contDiff_partitionLocal.comp (contDiff_compactProductCutoff η α)

theorem compactProductCutoff_eq_zero_of_outer_le_abs {η α : ℝ} (hα : 0 < α)
    {v : Fin n → ℝ} (hv : ∃ i, 3 * α / 4 ≤ |v i|) :
    compactProductCutoff η α v = 0 := by
  obtain ⟨i, hi⟩ := hv
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    (flatBump_zero_of_outer_le_abs (cutoffSteepness_odd η) (by linarith) hi)

theorem compactLocalCutoff_eq_zero_of_outer_le_abs {η α : ℝ} (hα : 0 < α)
    {v : Fin n → ℝ} (hv : ∃ i, 3 * α / 4 ≤ |v i|) :
    compactLocalCutoff η α v = 0 := by
  simp only [compactLocalCutoff, compactProductCutoff_eq_zero_of_outer_le_abs hα hv,
    partitionLocal_zero]

theorem tsupport_compactLocalCutoff_subset_closedBall {η α : ℝ} (hα : 0 < α) :
    tsupport (compactLocalCutoff (n := n) η α) ⊆ Metric.closedBall 0 (3 * α / 4) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro v hv
  apply Metric.mem_closedBall.mpr
  apply (dist_pi_le_iff (by positivity : (0 : ℝ) ≤ 3 * α / 4)).mpr
  intro i
  by_contra hi
  apply hv
  apply compactLocalCutoff_eq_zero_of_outer_le_abs hα
  refine ⟨i, ?_⟩
  simpa only [Pi.zero_apply, dist_zero_right, Real.norm_eq_abs] using le_of_not_ge hi

theorem hasCompactSupport_compactLocalCutoff {η α : ℝ} (hα : 0 < α) :
    HasCompactSupport (compactLocalCutoff (n := n) η α) := by
  exact (isCompact_closedBall (0 : Fin n → ℝ) (3 * α / 4)).of_isClosed_subset
    isClosed_closure (tsupport_compactLocalCutoff_subset_closedBall hα)

theorem compactLocalCutoff_eq_one_of_inner {η α : ℝ} (hα : 0 < α)
    {v : Fin n → ℝ} (hv : ∀ i, |v i| ≤ α / 2) : compactLocalCutoff η α v = 1 := by
  have hprod : compactProductCutoff η α v = 1 := Finset.prod_eq_one (fun i hi ↦
    flatBump_one_of_mem_inner (cutoffSteepness_odd η) (by linarith) (abs_le.mp (hv i)))
  simp only [compactLocalCutoff, hprod, partitionLocal_one]

theorem compactProductCutoff_eq_torusCutoff {η α : ℝ} (hα : 0 < α)
    (hαhalf : α < 1 / 2) (v : Fin n → ℝ) (hv : ∀ i, |v i| ≤ 1 / 2) :
    compactProductCutoff η α v = torusCutoff η α 0 (fun i ↦ (v i : UnitAddCircle)) := by
  unfold compactProductCutoff torusCutoff
  apply Finset.prod_congr rfl
  intro i hi
  simp only [Pi.zero_apply, sub_zero, circleGevreyBump_coe, gevreyPeriodicBump]
  simpa only [Int.cast_zero, add_zero] using
    (periodicFlatBump_eq_translate (cutoffSteepness_odd η) (by linarith)
      (by linarith) 0 (by simpa using hv i)).symm

theorem compactLocalCutoff_eq_torusLocalCutoff {η α : ℝ} (hα : 0 < α)
    (hαhalf : α < 1 / 2) (v : Fin n → ℝ) (hv : ∀ i, |v i| ≤ 1 / 2) :
    compactLocalCutoff η α v =
      torusLocalCutoff η α 0 (fun i ↦ (v i : UnitAddCircle)) := by
  simp only [compactLocalCutoff, torusLocalCutoff,
    compactProductCutoff_eq_torusCutoff hα hαhalf v hv]

theorem hasGevreyDerivBoundAt_compactScalarBump {η α : ℝ} (hη : 0 < η)
    (hα : 0 < α) (x : ℝ) :
    HasGevreyDerivBoundAt (flatBump (cutoffSteepness η) (α / 2) (3 * α / 4)) x η
      (gevreyPeriodicBumpAmplitude η) (gevreyPeriodicBumpBase η α) := by
  have h := hasGevreyDerivBoundAt_flatBump (cutoffSteepness_odd η)
    (inv_cutoffSteepness_le hη) (by linarith : α / 2 < 3 * α / 4) x
  change HasGevreyDerivBoundAt _ x η (flatBumpAmplitude (cutoffSteepness η)) _
  convert h using 1
  unfold gevreyPeriodicBumpBase flatBumpBase
  field_simp
  ring

theorem compactProductCutoff_update_eq_prod (η α : ℝ) (v : Fin n → ℝ)
    (i : Fin n) (t : ℝ) :
    compactProductCutoff η α (Function.update v i t) =
      (∏ j ∈ Finset.univ.erase i, flatBump (cutoffSteepness η) (α / 2) (3 * α / 4) (v j)) *
        flatBump (cutoffSteepness η) (α / 2) (3 * α / 4) t := by
  classical
  unfold compactProductCutoff
  rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i)]
  simp only [Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

theorem hasGevreyDerivBoundAt_compactProductCutoff_update {η α : ℝ} (hη : 0 < η)
    (hα : 0 < α) (v : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    HasGevreyDerivBoundAt (fun u ↦ compactProductCutoff η α (Function.update v i u)) t η
      (gevreyPeriodicBumpAmplitude η) (gevreyPeriodicBumpBase η α) := by
  classical
  let C : ℝ := ∏ j ∈ Finset.univ.erase i,
    flatBump (cutoffSteepness η) (α / 2) (3 * α / 4) (v j)
  have hC0 : 0 ≤ C := Finset.prod_nonneg (fun j hj ↦ flatBump_nonneg _ _ _ _)
  have hC1 : C ≤ 1 := by
    calc
      C ≤ ∏ _j ∈ Finset.univ.erase i, (1 : ℝ) :=
        Finset.prod_le_prod₀ (fun j hj ↦ flatBump_nonneg _ _ _ _)
          (fun j hj ↦ flatBump_le_one _ _ _ _)
      _ = 1 := by simp
  have hAmp : |C| * gevreyPeriodicBumpAmplitude η ≤ gevreyPeriodicBumpAmplitude η := by
    rw [abs_of_nonneg hC0]
    exact mul_le_of_le_one_left (gevreyPeriodicBumpAmplitude_pos η).le hC1
  have h := ((hasGevreyDerivBoundAt_compactScalarBump hη hα t).const_mul C).mono_amplitude
    hAmp (gevreyPeriodicBumpBase_pos η hα).le
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall
    (fun u ↦ compactProductCutoff_update_eq_prod η α v i u))

theorem hasGevreyDerivBoundAt_compactLocalCutoff_update {η α : ℝ} (hη : 0 < η)
    (hα : 0 < α) (v : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    HasGevreyDerivBoundAt (fun u ↦ compactLocalCutoff η α (Function.update v i u)) t η
      (partitionAmplitude (gevreyPeriodicBumpAmplitude η))
      (partitionBase η (gevreyPeriodicBumpAmplitude η) (gevreyPeriodicBumpBase η α)) :=
  ((hasGevreyDerivBoundAt_compactProductCutoff_update hη hα v i t).partition hη.le
    (gevreyPeriodicBumpAmplitude_pos η).le (gevreyPeriodicBumpBase_pos η hα).le).1

end OptimalConvergenceRates.StretchedExponentialConvergence
