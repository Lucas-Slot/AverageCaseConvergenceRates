import OptimalConvergenceRates.StretchedExponentialConvergence.ConditionedFactors
import OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant.HeightFactors

/-!
# Assembling local increment factors and positive center heights

This assembly uses the exact local increment identity, nonnegative center heights,
disjoint cutoffs, and the exterior gap. The analytic local factors are supplied by
constant-center whitening. No lower bound on the positive center heights is needed.
-/

noncomputable section

open Finset Metric
open scoped ContDiff Topology

namespace OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant

variable {n : ℕ}

/-- One height and `n` rows per center, together with the exterior factor. -/
abbrev AllMinimaFactorIndex (Z : Finset (UnitAddTorus (Fin n))) :=
  Option (Z × Option (Fin n))

/-- Packing bound for the extended factor family. -/
def allMinimaFactorCount (n : ℕ) (α : ℝ) : ℝ :=
  ((n : ℝ) + 1) / (2 * α) ^ n + 1

theorem allMinimaFactorIndex_card_le {α : ℝ} (hα : 0 < α) (hαhalf : α < 1 / 2)
    (Z : Finset (UnitAddTorus (Fin n)))
    (hd : (Z : Set (UnitAddTorus (Fin n))).PairwiseDisjoint (fun z ↦ ball z α)) :
    (Fintype.card (AllMinimaFactorIndex Z) : ℝ) ≤ allMinimaFactorCount n α := by
  have hden : 0 < (2 * α) ^ n := pow_pos (by positivity) _
  have hcard : (Z.card : ℝ) ≤ 1 / (2 * α) ^ n :=
    (le_div_iff₀ hden).mpr (torus_disjoint_balls_card_mul_le_one Z hα hαhalf hd)
  simp only [AllMinimaFactorIndex, Fintype.card_option, Fintype.card_prod,
    Fintype.card_coe, Fintype.card_fin, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
    allMinimaFactorCount]
  calc
    (Z.card : ℝ) * (n + 1) + 1 ≤ (1 / (2 * α) ^ n) * (n + 1) + 1 := by gcongr
    _ = _ := by ring

/-- Height, local increments, and the exterior patch give the finite exact factorization. -/
theorem exists_gevrey_factors_of_local_increments
    (p : MvPolynomial (Fin n) ℝ) (Z : Finset (UnitAddTorus (Fin n)))
    {η α β U Bh C B : ℝ}
    (hη : 0 < η) (hα : 0 < α) (hαhalf : α < 1 / 2) (hβ : 0 < β)
    (hU : 0 ≤ U) (hBh : 0 ≤ Bh) (hC : 0 ≤ C) (_hB : 0 ≤ B)
    (hd : (Z : Set (UnitAddTorus (Fin n))).PairwiseDisjoint (fun z ↦ ball z α))
    (hgap : ∀ y, (∀ z ∈ Z, y ∉ ball z (α / 2)) → β ≤ centeredCosineLift p y)
    (hbudget : centeredCubeFourierNorm p ≤ U)
    (hpoly : ∀ y j s, HasGevreyDerivBoundAt (fun u ↦ centeredCosineLift p
      (fun i ↦ (Function.update y j u i : UnitAddCircle))) s η U Bh)
    (hheight : Real.sqrt U * partitionAmplitude (gevreyPeriodicBumpAmplitude η) ≤ C)
    (hcutoff : globalCutoffBase η α ≤ B)
    (hexterior : globalCutoffUniformAmplitude n η α * Real.sqrt U ≤ C)
    (hextbase : exteriorFactorBase η β U Bh (globalCutoffBase η α) ≤ B)
    (localFactor : Z → Fin n → UnitAddTorus (Fin n) → ℝ)
    (hcontinuous : ∀ z r, Continuous (localFactor z r))
    (hsmooth : ∀ z r, ContDiff ℝ ∞ (fun y : Fin n → ℝ ↦
      localFactor z r (fun i ↦ (y i : UnitAddCircle))))
    (hlocal : ∀ z r y j s, HasGevreyDerivBoundAt (fun u ↦ localFactor z r
      (fun i ↦ (Function.update y j u i : UnitAddCircle))) s η C B)
    (hincrement : ∀ z y, ∑ r, localFactor z r y ^ 2 =
      torusLocalCutoff η α z y ^ 2 * (centeredCosineLift p y - centeredCosineLift p z)) :
    ∃ N : ℕ, ∃ g : Fin N → C(UnitAddTorus (Fin n), ℂ),
      (N : ℝ) ≤ allMinimaFactorCount n α ∧
      (∀ a, HasTorusGevreyBound (g a) η C B) ∧
      ∀ y, cosineLift p y - polyMin p = ∑ a, ‖g a y‖ ^ 2 := by
  classical
  let patch (z : Z) : Option (Fin n) → UnitAddTorus (Fin n) → ℝ
    | none => localHeightFactor p η α z
    | some r => localFactor z r
  let f : AllMinimaFactorIndex Z → UnitAddTorus (Fin n) → ℝ
    | none => torusExteriorFactor p η α β Z
    | some (z, r) => patch z r
  have hpatch (z : Z) (y : UnitAddTorus (Fin n)) :
      ∑ r, patch z r y ^ 2 = torusLocalCutoff η α z y ^ 2 * centeredCosineLift p y := by
    simp only [Fintype.sum_option, patch, localHeightFactor_sq, hincrement]
    ring
  have hheightBound (z : Z) (y : Fin n → ℝ) (j : Fin n) (s : ℝ) :
      HasGevreyDerivBoundAt (fun u ↦ localHeightFactor p η α z
        (fun i ↦ (Function.update y j u i : UnitAddCircle))) s η C B := by
    have h := hasGevreyDerivBoundAt_localHeightFactor_update
      p hη hα hαhalf hbudget z y j s
    exact (h.mono_amplitude hheight (globalCutoffBase_pos η hα).le).mono_base
      hC (globalCutoffBase_pos η hα).le hcutoff
  have hextBound (y : Fin n → ℝ) (j : Fin n) (s : ℝ) :
      HasGevreyDerivBoundAt (fun u ↦ torusExteriorFactor p η α β Z
        (fun i ↦ (Function.update y j u i : UnitAddCircle))) s η C B := by
    have h := hasGevreyDerivBoundAt_torusExteriorFactor_update_of_gap hd hgap
      hη hα hαhalf hβ hU hBh y j s (hpoly y j s)
    have hbase : 0 ≤ exteriorFactorBase η β U Bh (globalCutoffBase η α) := by
      unfold exteriorFactorBase
      exact mul_nonneg (by norm_num) ((globalCutoffBase_pos η hα).le.trans (le_max_left _ _))
    exact (h.mono_amplitude hexterior hbase).mono_base hC hbase hextbase
  apply exists_fin_complex_factors_of_real_factors f (fun y ↦ cosineLift p y - polyMin p)
    (allMinimaFactorIndex_card_le hα hαhalf Z hd)
  · intro a
    cases a with
    | none => exact continuous_torusExteriorFactor p hη hα hαhalf hβ Z
    | some a =>
      rcases a with ⟨z, r⟩
      cases r with
      | none => exact continuous_localHeightFactor p hη hα hαhalf z
      | some r => exact hcontinuous z r
  · intro a
    cases a with
    | none => exact contDiff_realTorusExteriorFactor p hη hα hαhalf hβ Z
    | some a =>
      rcases a with ⟨z, r⟩
      cases r with
      | none => exact contDiff_realLocalHeightFactor p hη hα hαhalf z
      | some r => exact hsmooth z r
  · intro a y j s
    cases a with
    | none => exact hextBound y j s
    | some a =>
      rcases a with ⟨z, r⟩
      cases r with
      | none => exact hheightBound z y j s
      | some r => exact hlocal z r y j s
  · intro y
    change centeredCosineLift p y = ∑ a, f a y ^ 2
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    change centeredCosineLift p y = torusExteriorFactor p η α β Z y ^ 2 +
      ∑ z, ∑ r, patch z r y ^ 2
    simp_rw [hpatch]
    rw [Finset.sum_coe_sort Z (fun z ↦ torusLocalCutoff η α z y ^ 2 * centeredCosineLift p y),
      ← Finset.sum_mul, torusExteriorFactor_sq_of_gap hd hgap hα hαhalf hβ y]
    rw [← add_mul, globalExteriorCutoff_partition hα Z hd y, one_mul]

end OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant
