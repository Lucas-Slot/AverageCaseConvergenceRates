import Mathlib.Algebra.Order.Archimedean.Basic
import OptimalConvergenceRates.AverageCase.Kostlan.JetScaling
import OptimalConvergenceRates.AverageCase.Kostlan.Moments
import OptimalConvergenceRates.AverageCase.UpperBounds.CriticalHessian

/-!
# Geometry of the dyadic normalization cover

The normalized small-Hessian event is covered by raw small-Hessian events on dyadic
Bombieri--Weyl shells.  This isolates the deterministic homogeneity argument from the
probabilistic summation.
-/

open MeasureTheory Set

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan

/-- The shell on which the Bombieri--Weyl radius lies between consecutive powers of two. -/
def dyadicBWShell (n D j : ℕ) : Set (Form n D) :=
  {G | (2 : ℝ) ^ j ≤ G.bwNorm ∧ G.bwNorm < (2 : ℝ) ^ (j + 1)}

/-- A measurable-up-to-null-sets cover of the normalized bad event, expressed entirely in
terms of raw small-Hessian events. -/
def normalizedSmallHessianCover (n D : ℕ) (t : ℝ) : Set (Form n D) :=
  rawSmallHessianEvent n D t ∪
    ⋃ j : ℕ, dyadicBWShell n D j ∩
      rawSmallHessianEvent n D ((2 : ℝ) ^ (j + 1) * t)

theorem Form.eq_zero_of_bwNorm_eq_zero {n D : ℕ} {G : Form n D}
    (hG : G.bwNorm = 0) : G = 0 := by
  have hz : formToStandard G = 0 := by
    apply norm_eq_zero.mp
    simpa [Form.bwNorm_eq_norm_formToStandard] using hG
  rw [← standardToForm_formToStandard G, hz]
  ext a
  simp [standardToForm]

/-- In dimension at least two the zero form belongs to every positive raw small-Hessian
event; two coordinate vectors supply the orthonormal witnesses. -/
theorem smallCriticalHessian_zero {n D : ℕ} (hn : 2 ≤ n) {eps : ℝ} (heps : 0 ≤ eps) :
    SmallCriticalHessian (0 : Form n D) eps := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi : i₀ ≠ i₁ := by
    simp [i₀, i₁]
  let x : Fin n → ℝ := Pi.single i₀ 1
  let v : Fin n → ℝ := Pi.single i₁ 1
  refine ⟨x, v, ?_, ?_, ?_, ?_, ?_⟩
  · rw [euclideanNorm]
    have hsum : (∑ i, x i ^ 2) = 1 := by
      calc
        (∑ i, x i ^ 2) = x i₀ ^ 2 := by
          apply Fintype.sum_eq_single i₀
          intro j hj
          simp [x, Pi.single_apply, hj]
        _ = 1 := by simp [x]
    rw [hsum]
    norm_num
  · rw [euclideanNorm]
    have hsum : (∑ i, v i ^ 2) = 1 := by
      calc
        (∑ i, v i ^ 2) = v i₁ ^ 2 := by
          apply Fintype.sum_eq_single i₁
          intro j hj
          simp [v, Pi.single_apply, hj]
        _ = 1 := by simp [v]
    rw [hsum]
    norm_num
  · rw [dot]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j = i₀
    · subst j
      simp [x, v, hi]
    · simp [x, hj]
  · ext i
    simp [Form.sphereGradient, Form.ambientGradient, tangentProject, dot]
  · simpa [Form.tangentHessianApply, Form.ambientHessian, Form.radialDerivative,
      Form.ambientGradient, tangentProject, dot, euclideanNorm] using heps

/-- A normalized bad form of positive radius is raw-bad at the correspondingly scaled
threshold. -/
theorem smallCriticalHessian_of_normalized {n D : ℕ} {G : Form n D} {t : ℝ}
    (hR : 0 < G.bwNorm) (h : SmallCriticalHessian G.bwNormalize t) :
    SmallCriticalHessian G (G.bwNorm * t) := by
  have hs := smallCriticalHessian_smul hR.le h
  rw [Form.bwNorm_smul_bwNormalize G hR] at hs
  exact hs

/-- The actual normalized bad event is contained in its dyadic raw-event cover. -/
theorem normalizedSmallHessianEvent_subset_cover {n D : ℕ} (hn : 2 ≤ n)
    {t : ℝ} (ht : 0 < t) :
    normalizedSmallHessianEvent n D t ⊆ normalizedSmallHessianCover n D t := by
  intro G hG
  by_cases hRle : G.bwNorm ≤ 1
  · apply Or.inl
    rcases hG with hRzero | hsmall
    · rw [Form.eq_zero_of_bwNorm_eq_zero hRzero]
      exact smallCriticalHessian_zero hn ht.le
    · by_cases hRzero : G.bwNorm = 0
      · rw [Form.eq_zero_of_bwNorm_eq_zero hRzero]
        exact smallCriticalHessian_zero hn ht.le
      · have hRpos : 0 < G.bwNorm :=
          lt_of_le_of_ne (Form.bwNorm_nonneg G) (Ne.symm hRzero)
        have hscaled := smallCriticalHessian_of_normalized hRpos hsmall
        rcases hscaled with ⟨x, v, hx, hv, hxv, hgrad, hhess⟩
        refine ⟨x, v, hx, hv, hxv, hgrad, hhess.trans ?_⟩
        exact mul_le_of_le_one_left ht.le hRle
  · have hRone : 1 ≤ G.bwNorm := le_of_lt (lt_of_not_ge hRle)
    obtain ⟨j, hjlower, hjupper⟩ := exists_nat_pow_near hRone (by norm_num : (1 : ℝ) < 2)
    apply Or.inr
    refine Set.mem_iUnion.2 ⟨j, ?_⟩
    refine ⟨⟨hjlower, hjupper⟩, ?_⟩
    rcases hG with hRzero | hsmall
    · exfalso
      have hRpos : 0 < G.bwNorm := lt_of_lt_of_le (by positivity) hjlower
      exact hRpos.ne' hRzero
    · have hRpos : 0 < G.bwNorm := lt_of_lt_of_le (by positivity) hjlower
      have hscaled := smallCriticalHessian_of_normalized hRpos hsmall
      rcases hscaled with ⟨x, v, hx, hv, hxv, hgrad, hhess⟩
      refine ⟨x, v, hx, hv, hxv, hgrad, hhess.trans ?_⟩
      exact mul_le_mul_of_nonneg_right hjupper.le ht.le

/-- Dyadic radius shells are Borel measurable. -/
theorem measurableSet_dyadicBWShell (n D j : ℕ) :
    MeasurableSet (dyadicBWShell n D j) := by
  change MeasurableSet
    ({G : Form n D | (2 : ℝ) ^ j ≤ G.bwNorm} ∩
      {G : Form n D | G.bwNorm < (2 : ℝ) ^ (j + 1)})
  exact (Form.measurable_bwNorm measurableSet_Ici).inter
    (Form.measurable_bwNorm measurableSet_Iio)

/-- Distinct dyadic radius shells are disjoint. -/
theorem pairwise_disjoint_dyadicBWShell (n D : ℕ) :
    Pairwise (fun i j ↦ Disjoint (dyadicBWShell n D i) (dyadicBWShell n D j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro G hiG hjG
  rcases lt_or_gt_of_ne hij with hijlt | hjilt
  · have hpow : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j :=
      pow_le_pow_right₀ (by norm_num) (Nat.succ_le_iff.mpr hijlt)
    exact (not_le_of_gt (hiG.2.trans_le hpow)) hjG.1
  · have hpow : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ i :=
      pow_le_pow_right₀ (by norm_num) (Nat.succ_le_iff.mpr hjilt)
    exact (not_le_of_gt (hjG.2.trans_le hpow)) hiG.1

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
