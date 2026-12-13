import OptimalConvergenceRates.StretchedExponentialConvergence.PeriodicCutoff
import OptimalConvergenceRates.StretchedExponentialConvergence.Conditioning
import OptimalConvergenceRates.StretchedExponentialConvergence.PartitionOfSquares
import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# Quantitative local cutoffs on the product torus

Products of the scalar periodic cutoffs localize to sup-metric balls. Along each
coordinate line all other factors are constants in `[0,1]`, so the scalar derivative
budget is independent of the dimension. Normalization gives local partitions of squares.
-/

noncomputable section

open Finset Metric
open scoped ContDiff Topology

namespace OptimalConvergenceRates.StretchedExponentialConvergence

variable {n : ℕ}

theorem circleGevreyBump_mem_Icc {η α : ℝ} (hα : 0 < α) (hαhalf : α < 1 / 2)
    (y : UnitAddCircle) : circleGevreyBump η α y ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
  exact gevreyPeriodicBump_mem_Icc hα hαhalf x

theorem circleGevreyBump_eq_one_of_norm_le {η α : ℝ} (hα : 0 < α)
    (hαhalf : α < 1 / 2) {y : UnitAddCircle} (hy : ‖y‖ ≤ α / 2) :
    circleGevreyBump η α y = 1 := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
  apply gevreyPeriodicBump_eq_one hα hαhalf
  refine ⟨-round x, ?_⟩
  simpa only [UnitAddCircle.norm_eq, Int.cast_neg, sub_eq_add_neg] using hy

theorem circleGevreyBump_eq_zero_of_norm_ge {η α : ℝ} (hα : 0 < α)
    {y : UnitAddCircle} (hy : 3 * α / 4 ≤ ‖y‖) : circleGevreyBump η α y = 0 := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
  apply gevreyPeriodicBump_eq_zero hα
  intro m
  rw [UnitAddCircle.norm_eq] at hy
  have hround : |x - (round x : ℝ)| ≤ |x + (m : ℝ)| := by
    simpa only [Int.cast_neg, sub_neg_eq_add] using round_le x (-m)
  exact hy.trans hround

/-- A product cutoff centered at `z`, using the canonical sup metric on the torus. -/
def torusCutoff (η α : ℝ) (z y : UnitAddTorus (Fin n)) : ℝ :=
  ∏ i, circleGevreyBump η α (y i - z i)

/-- The smooth real-coordinate lift of the product cutoff. -/
def realTorusCutoff (η α : ℝ) (z : UnitAddTorus (Fin n)) (y : Fin n → ℝ) : ℝ :=
  torusCutoff η α z (fun i ↦ (y i : UnitAddCircle))

theorem realTorusCutoff_eq_prod (η α : ℝ) (w y : Fin n → ℝ) :
    realTorusCutoff η α (fun i ↦ (w i : UnitAddCircle)) y =
      ∏ i, gevreyPeriodicBump η α (y i - w i) := by
  simp only [realTorusCutoff, torusCutoff, ← QuotientAddGroup.mk_sub,
    circleGevreyBump_coe]

theorem continuous_torusCutoff {η α : ℝ} (hη : 0 < η) (hα : 0 < α)
    (hαhalf : α < 1 / 2) (z : UnitAddTorus (Fin n)) : Continuous (torusCutoff η α z) := by
  have h := continuous_circleGevreyBump hη hα hαhalf
  unfold torusCutoff
  fun_prop

theorem contDiff_realTorusCutoff {η α : ℝ} (hη : 0 < η) (hα : 0 < α)
    (hαhalf : α < 1 / 2) (z : UnitAddTorus (Fin n)) :
    ContDiff ℝ ∞ (realTorusCutoff η α z) := by
  obtain ⟨w, rfl⟩ := exists_real_torus_representative z
  have heq : realTorusCutoff η α (fun i ↦ (w i : UnitAddCircle)) =
      fun y ↦ ∏ i, gevreyPeriodicBump η α (y i - w i) :=
    funext (realTorusCutoff_eq_prod η α w)
  rw [heq]
  apply contDiff_prod
  intro i hi
  exact (contDiff_gevreyPeriodicBump hη hα hαhalf).comp
    ((contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i).sub contDiff_const)

theorem torusCutoff_mem_Icc {η α : ℝ} (hα : 0 < α) (hαhalf : α < 1 / 2)
    (z y : UnitAddTorus (Fin n)) : torusCutoff η α z y ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact Finset.prod_nonneg (fun i hi ↦ (circleGevreyBump_mem_Icc hα hαhalf _).1)
  · calc
      torusCutoff η α z y ≤ ∏ _i : Fin n, (1 : ℝ) :=
        Finset.prod_le_prod₀ (fun i hi ↦ (circleGevreyBump_mem_Icc hα hαhalf _).1)
          (fun i hi ↦ (circleGevreyBump_mem_Icc hα hαhalf _).2)
      _ = 1 := by simp

theorem torusCutoff_eq_one_of_mem_closedBall {η α : ℝ} (hα : 0 < α)
    (hαhalf : α < 1 / 2) {z y : UnitAddTorus (Fin n)}
    (hy : y ∈ closedBall z (α / 2)) : torusCutoff η α z y = 1 := by
  apply Finset.prod_eq_one
  intro i hi
  apply circleGevreyBump_eq_one_of_norm_le hα hαhalf
  rw [← dist_eq_norm]
  exact (dist_le_pi_dist y z i).trans hy

theorem torusCutoff_eventuallyEq_one_of_mem_ball {η α : ℝ} (hα : 0 < α)
    (hαhalf : α < 1 / 2) {z y : UnitAddTorus (Fin n)}
    (hy : y ∈ ball z (α / 2)) : torusCutoff η α z =ᶠ[𝓝 y] fun _ ↦ 1 := by
  filter_upwards [isOpen_ball.mem_nhds hy] with w hw
  exact torusCutoff_eq_one_of_mem_closedBall hα hαhalf (mem_closedBall.mpr (mem_ball.mp hw).le)

theorem torusCutoff_eq_zero_of_not_mem_ball {η α : ℝ} (hα : 0 < α)
    {z y : UnitAddTorus (Fin n)} (hy : y ∉ ball z (3 * α / 4)) :
    torusCutoff η α z y = 0 := by
  classical
  by_contra hne
  apply hy
  apply (dist_pi_lt_iff (by positivity : (0 : ℝ) < 3 * α / 4)).mpr
  intro i
  by_contra hi
  have hz : circleGevreyBump η α (y i - z i) = 0 :=
    circleGevreyBump_eq_zero_of_norm_ge hα (by simpa only [dist_eq_norm] using le_of_not_gt hi)
  exact hne (Finset.prod_eq_zero (Finset.mem_univ i) hz)

theorem tsupport_torusCutoff_subset_closedBall {η α : ℝ} (hα : 0 < α)
    (z : UnitAddTorus (Fin n)) :
    tsupport (torusCutoff η α z) ⊆ closedBall z (3 * α / 4) := by
  apply closure_minimal _ isClosed_closedBall
  intro y hy
  have hball : y ∈ ball z (3 * α / 4) := by
    by_contra h
    exact hy (torusCutoff_eq_zero_of_not_mem_ball hα h)
  exact mem_closedBall.mpr (mem_ball.mp hball).le

theorem tsupport_torusCutoff_subset_ball {η α : ℝ} (hα : 0 < α)
    (z : UnitAddTorus (Fin n)) : tsupport (torusCutoff η α z) ⊆ ball z α := by
  intro y hy
  have h := tsupport_torusCutoff_subset_closedBall hα z hy
  exact mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp h) (by linarith))

/-- On a coordinate line only one factor varies. -/
theorem realTorusCutoff_update_eq_prod (η α : ℝ) (w y : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    realTorusCutoff η α (fun j ↦ (w j : UnitAddCircle)) (Function.update y i t) =
      (∏ j ∈ Finset.univ.erase i, gevreyPeriodicBump η α (y j - w j)) *
        gevreyPeriodicBump η α (t - w i) := by
  classical
  rw [realTorusCutoff_eq_prod, ← Finset.prod_erase_mul Finset.univ
    (fun j ↦ gevreyPeriodicBump η α (Function.update y i t j - w j)) (Finset.mem_univ i)]
  simp only [Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

/-- Coordinate derivative budgets are independent of dimension: the other factors are
constant along the coordinate line and their product belongs to `[0,1]`. -/
theorem hasGevreyDerivBoundAt_realTorusCutoff_update {η α : ℝ} (hη : 0 < η)
    (hα : 0 < α) (hαhalf : α < 1 / 2) (z : UnitAddTorus (Fin n))
    (y : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    HasGevreyDerivBoundAt (fun u ↦ realTorusCutoff η α z (Function.update y i u)) t η
      (gevreyPeriodicBumpAmplitude η) (gevreyPeriodicBumpBase η α) := by
  classical
  obtain ⟨w, rfl⟩ := exists_real_torus_representative z
  let C : ℝ := ∏ j ∈ Finset.univ.erase i, gevreyPeriodicBump η α (y j - w j)
  have hC0 : 0 ≤ C :=
    Finset.prod_nonneg (fun j hj ↦ (gevreyPeriodicBump_mem_Icc hα hαhalf _).1)
  have hC1 : C ≤ 1 := by
    calc
      C ≤ ∏ _j ∈ Finset.univ.erase i, (1 : ℝ) :=
        Finset.prod_le_prod₀ (fun j hj ↦ (gevreyPeriodicBump_mem_Icc hα hαhalf _).1)
          (fun j hj ↦ (gevreyPeriodicBump_mem_Icc hα hαhalf _).2)
      _ = 1 := by simp
  have hscalar : HasGevreyDerivBoundAt (fun u ↦ gevreyPeriodicBump η α (u - w i)) t η
      (gevreyPeriodicBumpAmplitude η) (gevreyPeriodicBumpBase η α) := by
    have h := HasGevreyDerivBoundAt.comp_affine
      (contDiff_gevreyPeriodicBump hη hα hαhalf) 1 (-w i)
      (hasGevreyDerivBoundAt_gevreyPeriodicBump hη hα hαhalf (1 * t + -w i))
    simpa only [one_mul, sub_eq_add_neg, abs_one] using h
  have hAmp : |C| * gevreyPeriodicBumpAmplitude η ≤ gevreyPeriodicBumpAmplitude η := by
    rw [abs_of_nonneg hC0]
    exact mul_le_of_le_one_left (gevreyPeriodicBumpAmplitude_pos η).le hC1
  have hscaled := (hscalar.const_mul C).mono_amplitude hAmp
    (gevreyPeriodicBumpBase_pos η hα).le
  apply hscaled.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (fun u ↦ realTorusCutoff_update_eq_prod η α w y i u)

/-- The normalized local member of the partition of squares. -/
def torusLocalCutoff (η α : ℝ) (z y : UnitAddTorus (Fin n)) : ℝ :=
  partitionLocal (torusCutoff η α z y)

/-- The normalized complementary member of the partition of squares. -/
def torusExteriorCutoff (η α : ℝ) (z y : UnitAddTorus (Fin n)) : ℝ :=
  partitionExterior (torusCutoff η α z y)

theorem torusLocalCutoff_sq_add_torusExteriorCutoff_sq (η α : ℝ)
    (z y : UnitAddTorus (Fin n)) :
    torusLocalCutoff η α z y ^ 2 + torusExteriorCutoff η α z y ^ 2 = 1 :=
  partitionLocal_sq_add_partitionExterior_sq _

theorem torusLocalCutoff_eq_one_of_mem_closedBall {η α : ℝ} (hα : 0 < α)
    (hαhalf : α < 1 / 2) {z y : UnitAddTorus (Fin n)}
    (hy : y ∈ closedBall z (α / 2)) : torusLocalCutoff η α z y = 1 := by
  simp only [torusLocalCutoff, torusCutoff_eq_one_of_mem_closedBall hα hαhalf hy,
    partitionLocal_one]

theorem torusExteriorCutoff_eventuallyEq_zero_of_mem_ball {η α : ℝ} (hα : 0 < α)
    (hαhalf : α < 1 / 2) {z y : UnitAddTorus (Fin n)}
    (hy : y ∈ ball z (α / 2)) : torusExteriorCutoff η α z =ᶠ[𝓝 y] fun _ ↦ 0 := by
  filter_upwards [torusCutoff_eventuallyEq_one_of_mem_ball (η := η) hα hαhalf hy] with w hw
  simp only [torusExteriorCutoff, hw, partitionExterior_one]

theorem torusExteriorCutoff_eq_one_of_not_mem_ball {η α : ℝ} (hα : 0 < α)
    {z y : UnitAddTorus (Fin n)} (hy : y ∉ ball z (3 * α / 4)) :
    torusExteriorCutoff η α z y = 1 := by
  simp only [torusExteriorCutoff, torusCutoff_eq_zero_of_not_mem_ball hα hy,
    partitionExterior_zero]

theorem torusExteriorCutoff_eventuallyEq_one_of_not_mem_closedBall {η α : ℝ}
    (hα : 0 < α) {z y : UnitAddTorus (Fin n)} (hy : y ∉ closedBall z (3 * α / 4)) :
    torusExteriorCutoff η α z =ᶠ[𝓝 y] fun _ ↦ 1 := by
  filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hy] with w hw
  apply torusExteriorCutoff_eq_one_of_not_mem_ball hα
  intro hb
  exact hw (mem_closedBall.mpr (mem_ball.mp hb).le)

theorem contDiff_realTorusLocalCutoff {η α : ℝ} (hη : 0 < η) (hα : 0 < α)
    (hαhalf : α < 1 / 2) (z : UnitAddTorus (Fin n)) :
    ContDiff ℝ ∞ (fun y : Fin n → ℝ ↦
      torusLocalCutoff η α z (fun i ↦ (y i : UnitAddCircle))) :=
  contDiff_partitionLocal.comp (contDiff_realTorusCutoff hη hα hαhalf z)

theorem contDiff_realTorusExteriorCutoff {η α : ℝ} (hη : 0 < η) (hα : 0 < α)
    (hαhalf : α < 1 / 2) (z : UnitAddTorus (Fin n)) :
    ContDiff ℝ ∞ (fun y : Fin n → ℝ ↦
      torusExteriorCutoff η α z (fun i ↦ (y i : UnitAddCircle))) :=
  contDiff_partitionExterior.comp (contDiff_realTorusCutoff hη hα hαhalf z)

theorem tsupport_torusLocalCutoff_subset_ball {η α : ℝ} (hα : 0 < α)
    (z : UnitAddTorus (Fin n)) : tsupport (torusLocalCutoff η α z) ⊆ ball z α := by
  apply Set.Subset.trans _ (tsupport_torusCutoff_subset_ball (η := η) hα z)
  apply closure_mono
  intro y hy hzero
  apply hy
  simp only [torusLocalCutoff, hzero, partitionLocal_zero]

/-- Normalize each coordinate slice with the explicit scalar partition constants. -/
theorem hasGevreyDerivBoundAt_normalizedTorusCutoff_update {η α : ℝ} (hη : 0 < η)
    (hα : 0 < α) (hαhalf : α < 1 / 2) (z : UnitAddTorus (Fin n))
    (y : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    HasGevreyDerivBoundAt (fun u ↦
      torusLocalCutoff η α z (fun j ↦ (Function.update y i u j : UnitAddCircle))) t η
        (partitionAmplitude (gevreyPeriodicBumpAmplitude η))
        (partitionBase η (gevreyPeriodicBumpAmplitude η) (gevreyPeriodicBumpBase η α)) ∧
    HasGevreyDerivBoundAt (fun u ↦
      torusExteriorCutoff η α z (fun j ↦ (Function.update y i u j : UnitAddCircle))) t η
        (partitionAmplitude (gevreyPeriodicBumpAmplitude η))
        (partitionBase η (gevreyPeriodicBumpAmplitude η) (gevreyPeriodicBumpBase η α)) := by
  exact (hasGevreyDerivBoundAt_realTorusCutoff_update hη hα hαhalf z y i t).partition
    hη.le (gevreyPeriodicBumpAmplitude_pos η).le (gevreyPeriodicBumpBase_pos η hα).le

/-- Disjoint conditioning balls allow at most one local exterior transition at a point. -/
theorem torusExteriorCutoff_at_most_one_active {η α : ℝ} (hα : 0 < α)
    (Z : Finset (UnitAddTorus (Fin n)))
    (hd : (Z : Set (UnitAddTorus (Fin n))).PairwiseDisjoint (fun z ↦ ball z α))
    (y : UnitAddTorus (Fin n)) {z w : UnitAddTorus (Fin n)}
    (hz : z ∈ Z) (hw : w ∈ Z)
    (hzactive : torusExteriorCutoff η α z y ≠ 1)
    (hwactive : torusExteriorCutoff η α w y ≠ 1) : z = w := by
  have hzball : y ∈ ball z (3 * α / 4) := by
    by_contra h
    exact hzactive (torusExteriorCutoff_eq_one_of_not_mem_ball hα h)
  have hwball : y ∈ ball w (3 * α / 4) := by
    by_contra h
    exact hwactive (torusExteriorCutoff_eq_one_of_not_mem_ball hα h)
  have hzy : y ∈ ball z α := mem_ball.mpr ((mem_ball.mp hzball).trans (by linarith))
  have hwy : y ∈ ball w α := mem_ball.mpr ((mem_ball.mp hwball).trans (by linarith))
  by_contra hne
  exact Set.disjoint_left.mp (hd hz hw hne) hzy hwy

end OptimalConvergenceRates.StretchedExponentialConvergence
