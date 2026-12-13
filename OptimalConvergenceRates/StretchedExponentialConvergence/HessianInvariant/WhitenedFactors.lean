import OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant.WhitenedTaylor
import OptimalConvergenceRates.StretchedExponentialConvergence.PeriodicLocalFactors

/-!
# Local square factors in fixed whitened coordinates

Constant coordinate matrices preserve the derivative base. Normalized triangular
rows therefore give supported and periodic factors with a single inverse-curvature
scale in their all-order Gevrey bounds.
-/

noncomputable section

open Matrix Finset
open scoped ContDiff Topology

namespace OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant

open AverageCase.UpperBounds

variable {n : ℕ}

theorem hasGevreyDerivBoundAt_mulVec_update (Q : Matrix (Fin n) (Fin n) ℝ)
    {K : ℝ} (_hK : 0 ≤ K) (hQ : ∀ i j, |Q i j| ≤ K)
    (y : Fin n → ℝ) (j i : Fin n) (t η : ℝ)
    (hy : ∀ k, |Function.update y j t k| ≤ 1) :
    HasGevreyDerivBoundAt (fun u ↦ Q.mulVec (Function.update y j u) i) t η
      ((n : ℝ) * K) 1 := by
  have h (k : Fin n) :=
    ((hasGevreyDerivBoundAt_update_apply y j k t η (hy k)).const_mul (Q i k)
      ).mono_amplitude (by simpa using hQ i k) (by norm_num)
  simpa only [Matrix.mulVec, dotProduct, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] using
      HasGevreyDerivBoundAt.finset_sum Finset.univ (fun k _ ↦ h k)

theorem contDiff_triangularRows_mulVec (n : ℕ) {a : ℝ} (ha : 0 < a)
    (S : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hS : ∀ i j, ContDiff ℝ ∞ (fun v ↦ S v i j))
    (Q : Matrix (Fin n) (Fin n) ℝ) (r : Fin n) :
    ContDiff ℝ ∞ (fun v ↦ dotProduct (scalarTriangularRows n a S r v) (Q.mulVec v)) := by
  apply ContDiff.sum
  intro i _
  apply (contDiff_scalarTriangularRows_entry n ha S hS r i).mul
  change ContDiff ℝ ∞ (fun v : Fin n → ℝ ↦ ∑ j, Q i j * v j)
  apply ContDiff.sum
  intro j _
  exact contDiff_const.mul (contDiff_apply ℝ (fun _ ↦ ℝ) j)

/-- Compactly supported local square root obtained from one triangular row. -/
def supportedWhitenedFactor {n : ℕ} (η α a : ℝ)
    (S : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (r : Fin n) (v : Fin n → ℝ) : ℝ :=
  compactLocalCutoff η α v * dotProduct (scalarTriangularRows n a S r v) (Q.mulVec v)

theorem supportedWhitenedFactor_eq_zero {n : ℕ} {η α a : ℝ} (hα : 0 < α)
    (S : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (r : Fin n) (v : Fin n → ℝ)
    (hv : ∃ i, 3 * α / 4 ≤ |v i|) : supportedWhitenedFactor η α a S Q r v = 0 := by
  simp only [supportedWhitenedFactor, compactLocalCutoff_eq_zero_of_outer_le_abs hα hv,
    zero_mul]

theorem contDiff_supportedWhitenedFactor {n : ℕ} (η α : ℝ) {a : ℝ} (ha : 0 < a)
    (S : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ)
    (hS : ∀ i j, ContDiff ℝ ∞ (fun x ↦ S x i j)) (r : Fin n) :
    ContDiff ℝ ∞ (supportedWhitenedFactor η α a S Q r) :=
  (contDiff_compactLocalCutoff η α).mul (contDiff_triangularRows_mulVec n ha S hS Q r)

/-- Parameter-only amplitude for a supported triangular factor. -/
def whitenedFactorAmplitude (n : ℕ) (η lo C K : ℝ) : ℝ :=
  partitionAmplitude (gevreyPeriodicBumpAmplitude η) *
    ((n : ℝ) * (triangularGevreyAmplitude n lo C * ((n : ℝ) * K)))

theorem whitenedFactorAmplitude_nonneg (n : ℕ) (η lo C : ℝ) {K : ℝ}
    (hK : 0 ≤ K) : 0 ≤ whitenedFactorAmplitude n η lo C K := by
  unfold whitenedFactorAmplitude
  exact mul_nonneg (partitionAmplitude_pos (gevreyPeriodicBumpAmplitude_pos η).le).le
    (mul_nonneg (Nat.cast_nonneg n) (mul_nonneg (triangularGevreyAmplitude_nonneg n lo C)
      (mul_nonneg (Nat.cast_nonneg n) hK)))

/-- Local spectral and entry bounds suffice for global coordinate Gevrey estimates. -/
theorem hasGevreyDerivBoundAt_supportedWhitenedFactor {n : ℕ}
    {η α a lo hi C B K : ℝ} (hη : 0 < η) (hα : 0 < α) (hαone : α ≤ 1)
    (ha : 0 < a) (hlo : 0 < lo) (hmargin : 2 * a < lo) (hC : 0 ≤ C) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (S : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : ∀ i j, |Q i j| ≤ K)
    (hS : ∀ v, (∀ i, |v i| < α) → Matrix.HasQuadraticBounds lo hi (S v))
    (hentries : ∀ y j t, (∀ i, |Function.update y j t i| < α) → ∀ i k,
      HasGevreyDerivBoundAt (fun u ↦ S (Function.update y j u) i k) t η C B)
    (r : Fin n) (y : Fin n → ℝ) (j : Fin n) (t : ℝ) :
    HasGevreyDerivBoundAt (fun u ↦ supportedWhitenedFactor η α a S Q r
      (Function.update y j u)) t η (whitenedFactorAmplitude n η lo C K)
      (localFactorBase n η α lo C B) := by
  by_cases hin : ∀ i, |Function.update y j t i| < α
  · have hrow (i : Fin n) : HasGevreyDerivBoundAt
        (fun u ↦ scalarTriangularRows n a S r (Function.update y j u) i) t η
        (triangularGevreyAmplitude n lo C) (triangularGevreyBase n η lo C B) := by
      have h := scalarTriangularRows_entry_hasGevreyDerivBoundAt n
        (S ∘ fun u ↦ Function.update y j u) (hentries y j t hin) hη.le hC hB hlo ha
        hmargin (hS _ hin) r i
      simpa only [scalarTriangularRows_comp] using h
    have hprod (i : Fin n) : HasGevreyDerivBoundAt
        (fun u ↦ scalarTriangularRows n a S r (Function.update y j u) i *
          Q.mulVec (Function.update y j u) i) t η (triangularGevreyAmplitude n lo C * ((n : ℝ) * K))
        (2 * max (triangularGevreyBase n η lo C B) 1) := by
      have h := (hrow i).mul_max
        (hasGevreyDerivBoundAt_mulVec_update Q hK hQ y j i t η
          (fun k ↦ (hin k).le.trans hαone)) hη.le
        (triangularGevreyAmplitude_nonneg n lo C) (by positivity)
        (triangularGevreyBase_nonneg n hlo hC hB) (by norm_num)
      exact h
    have hdot : HasGevreyDerivBoundAt
        (fun u ↦ dotProduct (scalarTriangularRows n a S r (Function.update y j u))
          (Q.mulVec (Function.update y j u))) t η
        ((n : ℝ) * (triangularGevreyAmplitude n lo C * ((n : ℝ) * K)))
        (2 * max (triangularGevreyBase n η lo C B) 1) := by
      simpa only [dotProduct, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] using HasGevreyDerivBoundAt.finset_sum Finset.univ (fun i _ ↦ hprod i)
    have hcutB : 0 ≤ partitionBase η (gevreyPeriodicBumpAmplitude η)
        (gevreyPeriodicBumpBase η α) := by
      unfold partitionBase
      exact mul_nonneg (by norm_num)
        ((gevreyPeriodicBumpBase_pos η hα).le.trans (le_max_left _ _))
    exact (hasGevreyDerivBoundAt_compactLocalCutoff_update hη hα y j t).mul_max hdot hη.le
      (partitionAmplitude_pos (gevreyPeriodicBumpAmplitude_pos η).le).le
      (mul_nonneg (Nat.cast_nonneg n) (mul_nonneg (triangularGevreyAmplitude_nonneg n lo C)
        (mul_nonneg (Nat.cast_nonneg n) hK))) hcutB
      (mul_nonneg (by norm_num) (le_trans (by norm_num) (le_max_right _ _)))
  · push Not at hin
    obtain ⟨i, hi⟩ := hin
    have hc : Continuous (fun u : ℝ ↦ |Function.update y j u i|) :=
      ((continuous_apply i).comp ((contDiff_update (𝕜 := ℝ) ∞ y j).continuous)).abs
    have hnear : ∀ᶠ u in 𝓝 t, 3 * α / 4 < |Function.update y j u i| :=
      hc.continuousAt.eventually (lt_mem_nhds (by linarith))
    apply hasGevreyDerivBoundAt_of_eventually_zero
    · filter_upwards [hnear] with u hu
      exact supportedWhitenedFactor_eq_zero hα S Q r _ ⟨i, hu.le⟩
    · exact whitenedFactorAmplitude_nonneg n η lo C hK
    · exact (localFactorBase_pos n η α lo C B).le

/-- A local triangular factor periodized around its torus center. -/
def periodicWhitenedFactor (η α a : ℝ)
    (S : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (r : Fin n)
    (z y : UnitAddTorus (Fin n)) : ℝ :=
  torusPeriodization (supportedWhitenedFactor η α a S Q r) (y - z)

theorem periodicWhitenedFactor_coe (η α a : ℝ)
    (S : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (r : Fin n) (w x : Fin n → ℝ) :
    periodicWhitenedFactor η α a S Q r (fun i ↦ (w i : UnitAddCircle))
      (fun i ↦ (x i : UnitAddCircle)) =
      latticePeriodization (supportedWhitenedFactor η α a S Q r) (x - w) :=
  torusPeriodization_sub_coe _ w x

theorem continuous_periodicWhitenedFactor {η α a : ℝ} (hα : 0 < α)
    (hαhalf : α < 1 / 2) (ha : 0 < a)
    (S : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ)
    (hS : ∀ i j, ContDiff ℝ ∞ (fun x ↦ S x i j)) (r : Fin n)
    (z : UnitAddTorus (Fin n)) : Continuous (periodicWhitenedFactor η α a S Q r z) :=
  (continuous_torusPeriodization (by linarith : 3 * α / 4 < 1 / 2)
    (supportedWhitenedFactor_eq_zero hα S Q r)
    (contDiff_supportedWhitenedFactor η α ha S Q hS r)).comp
      (continuous_id.sub continuous_const)

theorem contDiff_realPeriodicWhitenedFactor {η α a : ℝ} (hα : 0 < α)
    (hαhalf : α < 1 / 2) (ha : 0 < a)
    (S : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ)
    (hS : ∀ i j, ContDiff ℝ ∞ (fun x ↦ S x i j)) (r : Fin n)
    (z : UnitAddTorus (Fin n)) :
    ContDiff ℝ ∞ (fun x : Fin n → ℝ ↦
      periodicWhitenedFactor η α a S Q r z (fun i ↦ (x i : UnitAddCircle))) := by
  obtain ⟨w, rfl⟩ := exists_real_torus_representative z
  simpa only [periodicWhitenedFactor_coe, Function.comp_def, id_eq] using
    (contDiff_latticePeriodization (by linarith : 3 * α / 4 < 1 / 2)
      (supportedWhitenedFactor_eq_zero hα S Q r)
      (contDiff_supportedWhitenedFactor η α ha S Q hS r)).comp
        (contDiff_id.sub (contDiff_const (c := w)))

/-- Periodization and translation preserve the supported factor's derivative constants. -/
theorem hasGevreyDerivBoundAt_periodicWhitenedFactor_update
    {η α a lo hi C B K : ℝ} (hη : 0 < η) (hα : 0 < α) (hαhalf : α < 1 / 2)
    (ha : 0 < a) (hlo : 0 < lo) (hmargin : 2 * a < lo) (hC : 0 ≤ C) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (S : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : ∀ i j, |Q i j| ≤ K)
    (hS : ∀ v, (∀ i, |v i| < α) → Matrix.HasQuadraticBounds lo hi (S v))
    (hentries : ∀ y j t, (∀ i, |Function.update y j t i| < α) → ∀ i k,
      HasGevreyDerivBoundAt (fun u ↦ S (Function.update y j u) i k) t η C B)
    (r : Fin n) (z : UnitAddTorus (Fin n)) (y : Fin n → ℝ) (j : Fin n) (t : ℝ) :
    HasGevreyDerivBoundAt (fun u ↦ periodicWhitenedFactor η α a S Q r z
      (fun i ↦ (Function.update y j u i : UnitAddCircle))) t η
      (whitenedFactorAmplitude n η lo C K) (localFactorBase n η α lo C B) := by
  classical
  obtain ⟨w, rfl⟩ := exists_real_torus_representative z
  have hperiod (v : Fin n → ℝ) (i : Fin n) (s : ℝ) :=
    hasGevreyDerivBoundAt_latticePeriodization (by linarith : 3 * α / 4 < 1 / 2)
      (supportedWhitenedFactor_eq_zero hα S Q r)
      (hasGevreyDerivBoundAt_supportedWhitenedFactor hη hα (by linarith)
        ha hlo hmargin hC hB hK S Q hQ hS hentries r) v i s
  have hsmooth : ContDiff ℝ ∞ (fun s ↦
      latticePeriodization (supportedWhitenedFactor η α a S Q r)
        (Function.update (y - w) j s)) :=
    contDiff_iff_contDiffAt.mpr (fun s ↦ (hperiod (y - w) j s).smooth)
  have hshift := HasGevreyDerivBoundAt.comp_affine hsmooth 1 (-w j)
    (hperiod (y - w) j (1 * t + -w j))
  simp only [one_mul, abs_one] at hshift
  apply hshift.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro u
  dsimp only
  rw [periodicWhitenedFactor_coe]
  congr 1
  ext i
  by_cases hij : i = j <;> simp [hij, Function.update_of_ne, sub_eq_add_neg]

theorem periodicWhitenedFactor_eq_supported_of_centered {η α a : ℝ} (hα : 0 < α)
    (hαhalf : α < 1 / 2) (S : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : Fin n) {z y : UnitAddTorus (Fin n)} (v : Fin n → ℝ)
    (hv : (fun i ↦ (v i : UnitAddCircle)) = y - z) (hvhalf : ∀ i, |v i| ≤ 1 / 2) :
    periodicWhitenedFactor η α a S Q r z y = supportedWhitenedFactor η α a S Q r v := by
  rw [periodicWhitenedFactor, ← hv, torusPeriodization_coe]
  have h := latticePeriodization_eq_translate (by linarith : 3 * α / 4 < 1 / 2)
    (supportedWhitenedFactor_eq_zero (η := η) (a := a) hα S Q r) v 0
    (by simpa only [integerTranslate, Pi.zero_apply, Int.cast_zero, add_zero] using hvhalf)
  have hz : integerTranslate (0 : Fin n → ℤ) v = v := by
    ext i
    simp only [integerTranslate, Pi.zero_apply, Int.cast_zero, add_zero]
  rw [hz] at h
  exact h

/-- The local row identity becomes an exact identity for the periodic supported factors. -/
theorem sum_sq_periodicWhitenedFactor {η α a : ℝ} (hα : 0 < α) (hαhalf : α < 1 / 2)
    (S : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (h : UnitAddTorus (Fin n) → ℝ)
    (z : UnitAddTorus (Fin n))
    (hlocal : ∀ v : Fin n → ℝ, (∀ i, |v i| < α) →
      ∑ r, dotProduct (scalarTriangularRows n a S r v) (Q.mulVec v) ^ 2 =
        h (z + (fun i ↦ (v i : UnitAddCircle)))) (y : UnitAddTorus (Fin n)) :
    ∑ r, periodicWhitenedFactor η α a S Q r z y ^ 2 =
      torusLocalCutoff η α z y ^ 2 * h y := by
  obtain ⟨v, hv, hvhalf⟩ := exists_centered_torus_representative (y - z)
  have hfactor (r : Fin n) :=
    periodicWhitenedFactor_eq_supported_of_centered (η := η) (a := a)
      hα hαhalf S Q r v hv hvhalf
  have hcut := compactLocalCutoff_eq_torusLocalCutoff_of_centered
    (η := η) hα hαhalf v hv hvhalf
  simp_rw [hfactor, supportedWhitenedFactor, mul_pow]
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

end OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant
