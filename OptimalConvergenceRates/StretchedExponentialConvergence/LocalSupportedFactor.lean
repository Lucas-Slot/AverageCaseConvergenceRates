import OptimalConvergenceRates.StretchedExponentialConvergence.TriangularSmooth
import OptimalConvergenceRates.StretchedExponentialConvergence.CompactCutoff
import OptimalConvergenceRates.StretchedExponentialConvergence.SupportedPeriodization

/-!
# Supported local triangular factors

The derivative estimates require spectral control only in the conditioned open box.
Outside that box the strictly smaller cutoff support makes every derivative vanish.
-/

noncomputable section

open Matrix Finset
open scoped ContDiff Topology

namespace OptimalConvergenceRates.StretchedExponentialConvergence

open AverageCase.UpperBounds

/-- Coordinate functions have a unit Gevrey budget at points of the unit cube. -/
theorem hasGevreyDerivBoundAt_update_apply {n : ℕ} (y : Fin n → ℝ) (j i : Fin n)
    (t η : ℝ) (ht : |Function.update y j t i| ≤ 1) :
    HasGevreyDerivBoundAt (fun u ↦ Function.update y j u i) t η 1 1 := by
  by_cases hij : i = j
  · subst i
    simp only [Function.update_self] at ht ⊢
    refine ⟨contDiffAt_id, fun k ↦ ?_⟩
    by_cases hk0 : k = 0
    · simpa [hk0] using ht
    by_cases hk1 : k = 1
    · simp [hk1, iteratedDeriv_fun_id, gevreyWeight]
    · simp only [iteratedDeriv_fun_id, hk0, hk1, ↓reduceIte, abs_zero, one_pow, one_mul]
      exact (gevreyWeight_pos η k).le
  · simp only [Function.update_of_ne hij] at ht ⊢
    exact (HasGevreyDerivBoundAt.const (y i) t η 1 (by norm_num)).mono_amplitude ht
      (by norm_num)

/-- Compactly supported local square root obtained from one triangular row. -/
def supportedTriangularFactor {n : ℕ} (η α a : ℝ)
    (S : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (r : Fin n) (v : Fin n → ℝ) : ℝ :=
  compactLocalCutoff η α v * dotProduct (scalarTriangularRows n a S r v) v

theorem supportedTriangularFactor_eq_zero {n : ℕ} {η α a : ℝ} (hα : 0 < α)
    (S : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (r : Fin n) (v : Fin n → ℝ)
    (hv : ∃ i, 3 * α / 4 ≤ |v i|) : supportedTriangularFactor η α a S r v = 0 := by
  simp only [supportedTriangularFactor, compactLocalCutoff_eq_zero_of_outer_le_abs hα hv,
    zero_mul]

theorem contDiff_supportedTriangularFactor {n : ℕ} (η α : ℝ) {a : ℝ} (ha : 0 < a)
    (S : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hS : ∀ i j, ContDiff ℝ ∞ (fun x ↦ S x i j)) (r : Fin n) :
    ContDiff ℝ ∞ (supportedTriangularFactor η α a S r) :=
  (contDiff_compactLocalCutoff η α).mul (contDiff_scalarTriangularRows_dotProduct n ha S hS r)

/-- Parameter-only amplitude for a supported triangular factor. -/
def localFactorAmplitude (n : ℕ) (η lo C : ℝ) : ℝ :=
  partitionAmplitude (gevreyPeriodicBumpAmplitude η) *
    ((n : ℝ) * triangularGevreyAmplitude n lo C)

/-- Parameter-only derivative base for a supported triangular factor. -/
def localFactorBase (n : ℕ) (η α lo C B : ℝ) : ℝ :=
  2 * max (partitionBase η (gevreyPeriodicBumpAmplitude η) (gevreyPeriodicBumpBase η α))
    (2 * max (triangularGevreyBase n η lo C B) 1)

theorem localFactorAmplitude_nonneg (n : ℕ) (η lo C : ℝ) :
    0 ≤ localFactorAmplitude n η lo C := by
  unfold localFactorAmplitude
  exact mul_nonneg (partitionAmplitude_pos (gevreyPeriodicBumpAmplitude_pos η).le).le
    (mul_nonneg (Nat.cast_nonneg n) (triangularGevreyAmplitude_nonneg n lo C))

theorem localFactorBase_pos (n : ℕ) (η α lo C B : ℝ) :
    0 < localFactorBase n η α lo C B := by
  unfold localFactorBase
  have h : (0 : ℝ) < 2 * max (triangularGevreyBase n η lo C B) 1 :=
    mul_pos (by norm_num) (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
  exact mul_pos (by norm_num) (h.trans_le (le_max_right _ _))

/-- Local spectral and entry bounds suffice for global coordinate Gevrey estimates. -/
theorem hasGevreyDerivBoundAt_supportedTriangularFactor {n : ℕ}
    {η α a lo hi C B : ℝ} (hη : 0 < η) (hα : 0 < α) (hαone : α ≤ 1)
    (ha : 0 < a) (hlo : 0 < lo) (hmargin : 2 * a < lo) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (S : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hS : ∀ v, (∀ i, |v i| < α) → Matrix.HasQuadraticBounds lo hi (S v))
    (hentries : ∀ y j t, (∀ i, |Function.update y j t i| < α) → ∀ i k,
      HasGevreyDerivBoundAt (fun u ↦ S (Function.update y j u) i k) t η C B)
    (r : Fin n) (y : Fin n → ℝ) (j : Fin n) (t : ℝ) :
    HasGevreyDerivBoundAt (fun u ↦ supportedTriangularFactor η α a S r
      (Function.update y j u)) t η (localFactorAmplitude n η lo C)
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
          Function.update y j u i) t η (triangularGevreyAmplitude n lo C)
        (2 * max (triangularGevreyBase n η lo C B) 1) := by
      have h := (hrow i).mul_max
        (hasGevreyDerivBoundAt_update_apply y j i t η ((hin i).le.trans hαone)) hη.le
        (triangularGevreyAmplitude_nonneg n lo C) (by norm_num)
        (triangularGevreyBase_nonneg n hlo hC hB) (by norm_num)
      simpa only [mul_one] using h
    have hdot : HasGevreyDerivBoundAt
        (fun u ↦ dotProduct (scalarTriangularRows n a S r (Function.update y j u))
          (Function.update y j u)) t η ((n : ℝ) * triangularGevreyAmplitude n lo C)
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
      (mul_nonneg (Nat.cast_nonneg n) (triangularGevreyAmplitude_nonneg n lo C)) hcutB
      (mul_nonneg (by norm_num) (le_trans (by norm_num) (le_max_right _ _)))
  · push Not at hin
    obtain ⟨i, hi⟩ := hin
    have hc : Continuous (fun u : ℝ ↦ |Function.update y j u i|) :=
      ((continuous_apply i).comp ((contDiff_update (𝕜 := ℝ) ∞ y j).continuous)).abs
    have hnear : ∀ᶠ u in 𝓝 t, 3 * α / 4 < |Function.update y j u i| :=
      hc.continuousAt.eventually (lt_mem_nhds (by linarith))
    apply hasGevreyDerivBoundAt_of_eventually_zero
    · filter_upwards [hnear] with u hu
      exact supportedTriangularFactor_eq_zero hα S r _ ⟨i, hu.le⟩
    · exact localFactorAmplitude_nonneg n η lo C
    · exact (localFactorBase_pos n η α lo C B).le

end OptimalConvergenceRates.StretchedExponentialConvergence
