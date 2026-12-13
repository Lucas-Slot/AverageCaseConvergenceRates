import OptimalConvergenceRates.StretchedExponentialConvergence.LocalSupportedFactor

/-!
# Periodic local factors

Compactly supported triangular factors descend to the torus with the same coordinate
Gevrey constants. Their exact square identity follows from the single active translate.
-/

noncomputable section

open Matrix Finset
open scoped ContDiff Topology

namespace OptimalConvergenceRates.StretchedExponentialConvergence

open AverageCase.UpperBounds

variable {n : ℕ}

theorem torusPeriodization_sub_coe (g : (Fin n → ℝ) → ℝ) (w x : Fin n → ℝ) :
    torusPeriodization g ((fun i ↦ (x i : UnitAddCircle)) -
      (fun i ↦ (w i : UnitAddCircle))) = latticePeriodization g (x - w) := by
  have heq : ((fun i ↦ (x i : UnitAddCircle)) - (fun i ↦ (w i : UnitAddCircle))) =
      (fun i ↦ ((x - w) i : UnitAddCircle)) := by
    ext i
    simp only [Pi.sub_apply, AddCircle.coe_sub]
  rw [heq, torusPeriodization_coe]

/-- A local triangular factor periodized around its torus center. -/
def periodicLocalFactor (η α a : ℝ)
    (S : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (r : Fin n)
    (z y : UnitAddTorus (Fin n)) : ℝ :=
  torusPeriodization (supportedTriangularFactor η α a S r) (y - z)

theorem periodicLocalFactor_coe (η α a : ℝ)
    (S : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (r : Fin n) (w x : Fin n → ℝ) :
    periodicLocalFactor η α a S r (fun i ↦ (w i : UnitAddCircle))
      (fun i ↦ (x i : UnitAddCircle)) =
      latticePeriodization (supportedTriangularFactor η α a S r) (x - w) :=
  torusPeriodization_sub_coe _ w x

theorem continuous_periodicLocalFactor {η α a : ℝ} (hα : 0 < α)
    (hαhalf : α < 1 / 2) (ha : 0 < a)
    (S : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hS : ∀ i j, ContDiff ℝ ∞ (fun x ↦ S x i j)) (r : Fin n)
    (z : UnitAddTorus (Fin n)) : Continuous (periodicLocalFactor η α a S r z) :=
  (continuous_torusPeriodization (by linarith : 3 * α / 4 < 1 / 2)
    (supportedTriangularFactor_eq_zero hα S r)
    (contDiff_supportedTriangularFactor η α ha S hS r)).comp
      (continuous_id.sub continuous_const)

theorem contDiff_realPeriodicLocalFactor {η α a : ℝ} (hα : 0 < α)
    (hαhalf : α < 1 / 2) (ha : 0 < a)
    (S : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hS : ∀ i j, ContDiff ℝ ∞ (fun x ↦ S x i j)) (r : Fin n)
    (z : UnitAddTorus (Fin n)) :
    ContDiff ℝ ∞ (fun x : Fin n → ℝ ↦
      periodicLocalFactor η α a S r z (fun i ↦ (x i : UnitAddCircle))) := by
  obtain ⟨w, rfl⟩ := exists_real_torus_representative z
  simpa only [periodicLocalFactor_coe, Function.comp_def, id_eq] using
    (contDiff_latticePeriodization (by linarith : 3 * α / 4 < 1 / 2)
      (supportedTriangularFactor_eq_zero hα S r)
      (contDiff_supportedTriangularFactor η α ha S hS r)).comp
        (contDiff_id.sub (contDiff_const (c := w)))

/-- Periodization and translation preserve the supported factor's derivative constants. -/
theorem hasGevreyDerivBoundAt_periodicLocalFactor_update
    {η α a lo hi C B : ℝ} (hη : 0 < η) (hα : 0 < α) (hαhalf : α < 1 / 2)
    (ha : 0 < a) (hlo : 0 < lo) (hmargin : 2 * a < lo) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (S : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hS : ∀ v, (∀ i, |v i| < α) → Matrix.HasQuadraticBounds lo hi (S v))
    (hentries : ∀ y j t, (∀ i, |Function.update y j t i| < α) → ∀ i k,
      HasGevreyDerivBoundAt (fun u ↦ S (Function.update y j u) i k) t η C B)
    (r : Fin n) (z : UnitAddTorus (Fin n)) (y : Fin n → ℝ) (j : Fin n) (t : ℝ) :
    HasGevreyDerivBoundAt (fun u ↦ periodicLocalFactor η α a S r z
      (fun i ↦ (Function.update y j u i : UnitAddCircle))) t η
      (localFactorAmplitude n η lo C) (localFactorBase n η α lo C B) := by
  classical
  obtain ⟨w, rfl⟩ := exists_real_torus_representative z
  have hperiod (v : Fin n → ℝ) (i : Fin n) (s : ℝ) :=
    hasGevreyDerivBoundAt_latticePeriodization (by linarith : 3 * α / 4 < 1 / 2)
      (supportedTriangularFactor_eq_zero hα S r)
      (hasGevreyDerivBoundAt_supportedTriangularFactor hη hα (by linarith)
        ha hlo hmargin hC hB S hS hentries r) v i s
  have hsmooth : ContDiff ℝ ∞ (fun s ↦
      latticePeriodization (supportedTriangularFactor η α a S r)
        (Function.update (y - w) j s)) :=
    contDiff_iff_contDiffAt.mpr (fun s ↦ (hperiod (y - w) j s).smooth)
  have hshift := HasGevreyDerivBoundAt.comp_affine hsmooth 1 (-w j)
    (hperiod (y - w) j (1 * t + -w j))
  simp only [one_mul, abs_one] at hshift
  apply hshift.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro u
  dsimp only
  rw [periodicLocalFactor_coe]
  congr 1
  ext i
  by_cases hij : i = j <;> simp [hij, Function.update_of_ne, sub_eq_add_neg]

theorem integerTranslate_coe (m : Fin n → ℤ) (x : Fin n → ℝ) :
    (fun i ↦ (integerTranslate m x i : UnitAddCircle)) =
      (fun i ↦ (x i : UnitAddCircle)) := by
  ext i
  have hm : ((m i : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨m i, by simp⟩
  simp only [integerTranslate, AddCircle.coe_add, hm, add_zero]

/-- A centered real representative exists for every point of the product torus. -/
theorem exists_centered_torus_representative (y : UnitAddTorus (Fin n)) :
    ∃ v : Fin n → ℝ, (fun i ↦ (v i : UnitAddCircle)) = y ∧ ∀ i, |v i| ≤ 1 / 2 := by
  obtain ⟨x, hx⟩ := exists_real_torus_representative y
  obtain ⟨m, hm⟩ := exists_centered_integerTranslate x
  exact ⟨integerTranslate m x, (integerTranslate_coe m x).trans hx, hm⟩

theorem periodicLocalFactor_eq_supported_of_centered {η α a : ℝ} (hα : 0 < α)
    (hαhalf : α < 1 / 2) (S : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (r : Fin n) {z y : UnitAddTorus (Fin n)} (v : Fin n → ℝ)
    (hv : (fun i ↦ (v i : UnitAddCircle)) = y - z) (hvhalf : ∀ i, |v i| ≤ 1 / 2) :
    periodicLocalFactor η α a S r z y = supportedTriangularFactor η α a S r v := by
  rw [periodicLocalFactor, ← hv, torusPeriodization_coe]
  have h := latticePeriodization_eq_translate (by linarith : 3 * α / 4 < 1 / 2)
    (supportedTriangularFactor_eq_zero (η := η) (a := a) hα S r) v 0
    (by simpa only [integerTranslate, Pi.zero_apply, Int.cast_zero, add_zero] using hvhalf)
  have hz : integerTranslate (0 : Fin n → ℤ) v = v := by
    ext i
    simp only [integerTranslate, Pi.zero_apply, Int.cast_zero, add_zero]
  rw [hz] at h
  exact h

theorem compactLocalCutoff_eq_torusLocalCutoff_of_centered {η α : ℝ} (hα : 0 < α)
    (hαhalf : α < 1 / 2) {z y : UnitAddTorus (Fin n)} (v : Fin n → ℝ)
    (hv : (fun i ↦ (v i : UnitAddCircle)) = y - z) (hvhalf : ∀ i, |v i| ≤ 1 / 2) :
    compactLocalCutoff η α v = torusLocalCutoff η α z y := by
  rw [compactLocalCutoff_eq_torusLocalCutoff hα hαhalf v hvhalf, hv]
  simp only [torusLocalCutoff, torusCutoff, Pi.sub_apply, Pi.zero_apply, sub_zero]

/-- The local row identity becomes an exact identity for the periodic supported factors. -/
theorem sum_sq_periodicLocalFactor {η α a : ℝ} (hα : 0 < α) (hαhalf : α < 1 / 2)
    (S : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (h : UnitAddTorus (Fin n) → ℝ)
    (z : UnitAddTorus (Fin n))
    (hlocal : ∀ v : Fin n → ℝ, (∀ i, |v i| < α) →
      ∑ r, dotProduct (scalarTriangularRows n a S r v) v ^ 2 =
        h (z + (fun i ↦ (v i : UnitAddCircle)))) (y : UnitAddTorus (Fin n)) :
    ∑ r, periodicLocalFactor η α a S r z y ^ 2 =
      torusLocalCutoff η α z y ^ 2 * h y := by
  obtain ⟨v, hv, hvhalf⟩ := exists_centered_torus_representative (y - z)
  have hfactor (r : Fin n) :=
    periodicLocalFactor_eq_supported_of_centered (η := η) (a := a)
      hα hαhalf S r v hv hvhalf
  have hcut := compactLocalCutoff_eq_torusLocalCutoff_of_centered
    (η := η) hα hαhalf v hv hvhalf
  simp_rw [hfactor, supportedTriangularFactor, mul_pow]
  rw [← Finset.mul_sum, ← hcut]
  by_cases hzero : compactLocalCutoff η α v = 0
  · simp only [hzero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul]
  · have hinner (i : Fin n) : |v i| < α := by
      have hi : |v i| < 3 * α / 4 := lt_of_not_ge (fun hi ↦ hzero
        (compactLocalCutoff_eq_zero_of_outer_le_abs hα ⟨i, hi⟩))
      linarith
    have hpoint : z + (fun i ↦ (v i : UnitAddCircle)) = y := by
      rw [hv]
      abel
    rw [hlocal v hinner, hpoint]

end OptimalConvergenceRates.StretchedExponentialConvergence
