import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import OptimalConvergenceRates.AverageCase.UpperBounds.SmallHessianTail
import OptimalConvergenceRates.AverageCase.UpperBounds.CriticalHessianTopology
import OptimalConvergenceRates.AverageCase.UpperBounds.TailNormalizationGeometry

/-!
# Dyadic summation of weighted raw small-Hessian tails

The unweighted raw estimate controls the inner piece.  On the `j`-th radius shell the
fourth weighted estimate pays for normalization and leaves a summable geometric series.
-/

open MeasureTheory Set
open scoped ProbabilityTheory

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan

/-- The unweighted raw tail, rewritten as an event-indicator estimate. -/
def HasRawSmallHessianProbabilityTail (n D : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ eps : ℝ, 0 < eps →
    Integrable
      ((rawSmallHessianEvent n D eps).indicator (fun _G : Form n D ↦ (1 : ℝ)))
      (law n D) ∧
    ∫ G : Form n D,
        (rawSmallHessianEvent n D eps).indicator (fun _H : Form n D ↦ (1 : ℝ)) G
        ∂(law n D) ≤ C * eps ^ 2

/-- The fourth-weighted raw tail, rewritten as an event-indicator estimate. -/
def HasRawSmallHessianFourthTail (n D : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ eps : ℝ, 0 < eps →
    Integrable
      ((rawSmallHessianEvent n D eps).indicator
        (fun G : Form n D ↦ G.bwNorm ^ 4))
      (law n D) ∧
    ∫ G : Form n D,
        (rawSmallHessianEvent n D eps).indicator (fun H : Form n D ↦ H.bwNorm ^ 4) G
        ∂(law n D) ≤ C * eps ^ 2

theorem hasRawSmallHessianProbabilityTail_of_weighted {n D : ℕ}
    (hzero : HasWeightedSmallHessianTail n D 0) :
    HasRawSmallHessianProbabilityTail n D := by
  classical
  obtain ⟨C, hC, htail⟩ := hzero
  refine ⟨C, hC, ?_⟩
  intro eps heps
  have heq :
      (rawSmallHessianEvent n D eps).indicator (fun _G : Form n D ↦ (1 : ℝ)) =
        (fun G : Form n D ↦
          G.bwNorm ^ 0 * if SmallCriticalHessian G eps then 1 else 0) := by
    funext G
    by_cases hG : SmallCriticalHessian G eps <;>
      simp [rawSmallHessianEvent, Set.indicator, hG]
  simpa only [heq] using htail eps heps

theorem hasRawSmallHessianFourthTail_of_weighted {n D : ℕ}
    (hfour : HasWeightedSmallHessianTail n D 4) :
    HasRawSmallHessianFourthTail n D := by
  classical
  obtain ⟨C, hC, htail⟩ := hfour
  refine ⟨C, hC, ?_⟩
  intro eps heps
  have heq :
      (rawSmallHessianEvent n D eps).indicator (fun G : Form n D ↦ G.bwNorm ^ 4) =
        (fun G : Form n D ↦
          G.bwNorm ^ 4 * if SmallCriticalHessian G eps then 1 else 0) := by
    funext G
    by_cases hG : SmallCriticalHessian G eps <;>
      simp [rawSmallHessianEvent, Set.indicator, hG]
  simpa only [heq] using htail eps heps

/-- Raw small-Hessian events are Borel, hence null-measurable for every threshold. -/
theorem rawSmallHessianEvent_nullMeasurable {n D : ℕ} {eps : ℝ} :
    NullMeasurableSet (rawSmallHessianEvent n D eps) (law n D) :=
  (measurableSet_rawSmallHessianEvent n D eps).nullMeasurableSet

/-- The `j`-th raw bad piece in the dyadic normalization cover. -/
def dyadicSmallHessianPiece (n D : ℕ) (t : ℝ) (j : ℕ) : Set (Form n D) :=
  dyadicBWShell n D j ∩
    rawSmallHessianEvent n D ((2 : ℝ) ^ (j + 1) * t)

theorem dyadicSmallHessianPiece_nullMeasurable {n D : ℕ} {t : ℝ} (j : ℕ) :
    NullMeasurableSet (dyadicSmallHessianPiece n D t j) (law n D) := by
  apply (measurableSet_dyadicBWShell n D j).nullMeasurableSet.inter
  exact rawSmallHessianEvent_nullMeasurable

/-- Dyadic bad pieces remain pairwise disjoint because their radius shells are disjoint. -/
theorem pairwise_disjoint_dyadicSmallHessianPiece (n D : ℕ) (t : ℝ) :
    Pairwise (fun i j ↦
      Disjoint (dyadicSmallHessianPiece n D t i) (dyadicSmallHessianPiece n D t j)) := by
  intro i j hij
  exact (pairwise_disjoint_dyadicBWShell n D hij).mono inter_subset_left inter_subset_left

/-- The probability contribution of the `j`-th shell is bounded by a `4⁻ʲ` series. -/
theorem dyadicSmallHessianPiece_probability_bound {n D : ℕ} {C t : ℝ}
    (hfour : ∀ eps : ℝ, 0 < eps →
      Integrable
        ((rawSmallHessianEvent n D eps).indicator
          (fun G : Form n D ↦ G.bwNorm ^ 4))
        (law n D) ∧
      ∫ G : Form n D,
          (rawSmallHessianEvent n D eps).indicator
            (fun H : Form n D ↦ H.bwNorm ^ 4) G ∂(law n D) ≤ C * eps ^ 2)
    (ht : 0 < t) (j : ℕ) :
    ∫ G : Form n D in dyadicSmallHessianPiece n D t j, (1 : ℝ) ∂(law n D) ≤
      4 * C * t ^ 2 * ((1 : ℝ) / 4) ^ j := by
  let a : ℝ := (2 : ℝ) ^ j
  let eps : ℝ := (2 : ℝ) ^ (j + 1) * t
  let A := rawSmallHessianEvent n D eps
  let S := dyadicSmallHessianPiece n D t j
  have ha : 0 < a := by positivity
  have heps : 0 < eps := by positivity
  have hS : NullMeasurableSet S (law n D) :=
    dyadicSmallHessianPiece_nullMeasurable j
  have hSint : Integrable (S.indicator (fun _G : Form n D ↦ (1 : ℝ))) (law n D) :=
    (integrable_const 1).indicator₀ hS
  have hAint : Integrable (A.indicator (fun G : Form n D ↦ G.bwNorm ^ 4))
      (law n D) := (hfour eps heps).1
  have hmajorInt : Integrable
      (fun G : Form n D ↦ a⁻¹ ^ 4 * A.indicator (fun H ↦ H.bwNorm ^ 4) G)
      (law n D) := hAint.const_mul (a⁻¹ ^ 4)
  have hpoint (G : Form n D) :
      S.indicator (fun _H : Form n D ↦ (1 : ℝ)) G ≤
        a⁻¹ ^ 4 * A.indicator (fun H : Form n D ↦ H.bwNorm ^ 4) G := by
    by_cases hGS : G ∈ S
    · rw [indicator_of_mem hGS]
      have hGA : G ∈ A := hGS.2
      rw [indicator_of_mem hGA]
      have hlow : a ≤ G.bwNorm := hGS.1.1
      have hp : a ^ 4 ≤ G.bwNorm ^ 4 := pow_le_pow_left₀ ha.le hlow 4
      calc
        (1 : ℝ) ≤ G.bwNorm ^ 4 / a ^ 4 :=
          (le_div_iff₀ (pow_pos ha 4)).2 (by simpa using hp)
        _ = a⁻¹ ^ 4 * G.bwNorm ^ 4 := by field_simp
    · rw [indicator_of_notMem hGS]
      by_cases hGA : G ∈ A
      · rw [indicator_of_mem hGA]
        positivity
      · rw [indicator_of_notMem hGA]
        simp
  calc
    ∫ G : Form n D in S, (1 : ℝ) ∂(law n D) =
        ∫ G : Form n D, S.indicator (fun _H : Form n D ↦ (1 : ℝ)) G ∂(law n D) :=
      (integral_indicator₀ hS).symm
    _ ≤ ∫ G : Form n D,
        a⁻¹ ^ 4 * A.indicator (fun H : Form n D ↦ H.bwNorm ^ 4) G ∂(law n D) :=
      integral_mono hSint hmajorInt hpoint
    _ = a⁻¹ ^ 4 * ∫ G : Form n D,
        A.indicator (fun H : Form n D ↦ H.bwNorm ^ 4) G ∂(law n D) := by
      rw [integral_const_mul]
    _ ≤ a⁻¹ ^ 4 * (C * eps ^ 2) :=
      mul_le_mul_of_nonneg_left (hfour eps heps).2 (by positivity)
    _ = 4 * C * t ^ 2 * ((1 : ℝ) / 4) ^ j := by
      dsimp [a, eps]
      rw [pow_succ]
      field_simp
      have hquarter : ((1 : ℝ) / 4) ^ j * (2 : ℝ) ^ (j * 4) =
          (2 : ℝ) ^ (j * 2) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, div_pow, one_pow, ← pow_mul]
        field_simp
        ring_nf
      ring_nf
      rw [← hquarter]
      ring


/-- The first-radius contribution of the `j`-th shell is bounded by a `2⁻ʲ` series. -/
theorem dyadicSmallHessianPiece_radius_bound {n D : ℕ} {C t : ℝ}
    (hfour : ∀ eps : ℝ, 0 < eps →
      Integrable
        ((rawSmallHessianEvent n D eps).indicator
          (fun G : Form n D ↦ G.bwNorm ^ 4))
        (law n D) ∧
      ∫ G : Form n D,
          (rawSmallHessianEvent n D eps).indicator
            (fun H : Form n D ↦ H.bwNorm ^ 4) G ∂(law n D) ≤ C * eps ^ 2)
    (ht : 0 < t) (j : ℕ) :
    ∫ G : Form n D in dyadicSmallHessianPiece n D t j, G.bwNorm ∂(law n D) ≤
      4 * C * t ^ 2 * ((1 : ℝ) / 2) ^ j := by
  let a : ℝ := (2 : ℝ) ^ j
  let eps : ℝ := (2 : ℝ) ^ (j + 1) * t
  let A := rawSmallHessianEvent n D eps
  let S := dyadicSmallHessianPiece n D t j
  have ha : 0 < a := by positivity
  have heps : 0 < eps := by positivity
  have hS : NullMeasurableSet S (law n D) :=
    dyadicSmallHessianPiece_nullMeasurable j
  have hSint : Integrable (S.indicator (fun G : Form n D ↦ G.bwNorm)) (law n D) :=
    (integrable_bwNorm n D).indicator₀ hS
  have hAint : Integrable (A.indicator (fun G : Form n D ↦ G.bwNorm ^ 4))
      (law n D) := (hfour eps heps).1
  have hmajorInt : Integrable
      (fun G : Form n D ↦ a⁻¹ ^ 3 * A.indicator (fun H ↦ H.bwNorm ^ 4) G)
      (law n D) := hAint.const_mul (a⁻¹ ^ 3)
  have hpoint (G : Form n D) :
      S.indicator (fun H : Form n D ↦ H.bwNorm) G ≤
        a⁻¹ ^ 3 * A.indicator (fun H : Form n D ↦ H.bwNorm ^ 4) G := by
    by_cases hGS : G ∈ S
    · rw [indicator_of_mem hGS]
      have hGA : G ∈ A := hGS.2
      rw [indicator_of_mem hGA]
      have hR : 0 ≤ G.bwNorm := Form.bwNorm_nonneg G
      have hlow : a ≤ G.bwNorm := hGS.1.1
      have hp : a ^ 3 ≤ G.bwNorm ^ 3 := pow_le_pow_left₀ ha.le hlow 3
      calc
        G.bwNorm ≤ G.bwNorm ^ 4 / a ^ 3 := by
          rw [le_div_iff₀ (pow_pos ha 3)]
          nlinarith [mul_le_mul_of_nonneg_left hp hR]
        _ = a⁻¹ ^ 3 * G.bwNorm ^ 4 := by field_simp
    · rw [indicator_of_notMem hGS]
      by_cases hGA : G ∈ A
      · rw [indicator_of_mem hGA]
        positivity
      · rw [indicator_of_notMem hGA]
        simp
  calc
    ∫ G : Form n D in S, G.bwNorm ∂(law n D) =
        ∫ G : Form n D, S.indicator (fun H : Form n D ↦ H.bwNorm) G ∂(law n D) :=
      (integral_indicator₀ hS).symm
    _ ≤ ∫ G : Form n D,
        a⁻¹ ^ 3 * A.indicator (fun H : Form n D ↦ H.bwNorm ^ 4) G ∂(law n D) :=
      integral_mono hSint hmajorInt hpoint
    _ = a⁻¹ ^ 3 * ∫ G : Form n D,
        A.indicator (fun H : Form n D ↦ H.bwNorm ^ 4) G ∂(law n D) := by
      rw [integral_const_mul]
    _ ≤ a⁻¹ ^ 3 * (C * eps ^ 2) :=
      mul_le_mul_of_nonneg_left (hfour eps heps).2 (by positivity)
    _ = 4 * C * t ^ 2 * ((1 : ℝ) / 2) ^ j := by
      dsimp [a, eps]
      rw [pow_succ]
      field_simp
      have hhalf : ((1 : ℝ) / 2) ^ j * (2 : ℝ) ^ (j * 3) =
          (2 : ℝ) ^ (j * 2) := by
        rw [div_pow, one_pow]
        field_simp
        ring_nf
      ring_nf
      rw [← hhalf]
      ring


/-- The union of all dyadic small-Hessian pieces. -/
def dyadicSmallHessianUnion (n D : ℕ) (t : ℝ) : Set (Form n D) :=
  ⋃ j : ℕ, dyadicSmallHessianPiece n D t j

theorem dyadicSmallHessianUnion_probability_bound {n D : ℕ} {C t : ℝ}
    (hfour : ∀ eps : ℝ, 0 < eps →
      Integrable
        ((rawSmallHessianEvent n D eps).indicator
          (fun G : Form n D ↦ G.bwNorm ^ 4))
        (law n D) ∧
      ∫ G : Form n D,
          (rawSmallHessianEvent n D eps).indicator
            (fun H : Form n D ↦ H.bwNorm ^ 4) G ∂(law n D) ≤ C * eps ^ 2)
    (hC : 0 ≤ C) (ht : 0 < t) :
    ∫ G : Form n D in dyadicSmallHessianUnion n D t, (1 : ℝ) ∂(law n D) ≤
      8 * C * t ^ 2 := by
  let S : ℕ → Set (Form n D) := fun j ↦ dyadicSmallHessianPiece n D t j
  let b : ℝ := 4 * C * t ^ 2
  have hb : 0 ≤ b := by positivity
  have hnull (j : ℕ) : NullMeasurableSet (S j) (law n D) :=
    dyadicSmallHessianPiece_nullMeasurable j
  have hnonneg (j : ℕ) : 0 ≤ ∫ G : Form n D in S j, (1 : ℝ) ∂(law n D) :=
    integral_nonneg fun _ ↦ zero_le_one
  have hbound (j : ℕ) :
      ∫ G : Form n D in S j, (1 : ℝ) ∂(law n D) ≤ b * ((1 : ℝ) / 4) ^ j := by
    simpa [S, b] using
      dyadicSmallHessianPiece_probability_bound hfour ht j
  have hgeom : Summable (fun j : ℕ ↦ b * ((1 : ℝ) / 4) ^ j) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left b
  have hsum : Summable (fun j : ℕ ↦
      ∫ G : Form n D in S j, (1 : ℝ) ∂(law n D)) :=
    Summable.of_nonneg_of_le hnonneg hbound hgeom
  have hint : IntegrableOn (fun _G : Form n D ↦ (1 : ℝ)) (⋃ j, S j) (law n D) :=
    integrableOn_iUnion_of_summable_integral_norm
      (fun _j ↦ (integrable_const 1).integrableOn) (by simpa using hsum)
  have hpair : Pairwise (fun i j ↦ AEDisjoint (law n D) (S i) (S j)) := by
    intro i j hij
    exact (pairwise_disjoint_dyadicSmallHessianPiece n D t hij).aedisjoint
  calc
    ∫ G : Form n D in dyadicSmallHessianUnion n D t, (1 : ℝ) ∂(law n D) =
        ∑' j : ℕ, ∫ G : Form n D in S j, (1 : ℝ) ∂(law n D) := by
      rw [dyadicSmallHessianUnion]
      exact integral_iUnion_ae hnull hpair hint
    _ ≤ ∑' j : ℕ, b * ((1 : ℝ) / 4) ^ j :=
      hsum.tsum_le_tsum hbound hgeom
    _ ≤ 8 * C * t ^ 2 := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
      dsimp [b]
      norm_num
      nlinarith [sq_nonneg t]


theorem dyadicSmallHessianUnion_radius_bound {n D : ℕ} {C t : ℝ}
    (hfour : ∀ eps : ℝ, 0 < eps →
      Integrable
        ((rawSmallHessianEvent n D eps).indicator
          (fun G : Form n D ↦ G.bwNorm ^ 4))
        (law n D) ∧
      ∫ G : Form n D,
          (rawSmallHessianEvent n D eps).indicator
            (fun H : Form n D ↦ H.bwNorm ^ 4) G ∂(law n D) ≤ C * eps ^ 2)
    (ht : 0 < t) :
    ∫ G : Form n D in dyadicSmallHessianUnion n D t, G.bwNorm ∂(law n D) ≤
      8 * C * t ^ 2 := by
  let S : ℕ → Set (Form n D) := fun j ↦ dyadicSmallHessianPiece n D t j
  let b : ℝ := 4 * C * t ^ 2
  have hnull (j : ℕ) : NullMeasurableSet (S j) (law n D) :=
    dyadicSmallHessianPiece_nullMeasurable j
  have hnonneg (j : ℕ) : 0 ≤ ∫ G : Form n D in S j, G.bwNorm ∂(law n D) :=
    integral_nonneg fun G ↦ Form.bwNorm_nonneg G
  have hbound (j : ℕ) :
      ∫ G : Form n D in S j, G.bwNorm ∂(law n D) ≤ b * ((1 : ℝ) / 2) ^ j := by
    simpa [S, b] using dyadicSmallHessianPiece_radius_bound hfour ht j
  have hgeom : Summable (fun j : ℕ ↦ b * ((1 : ℝ) / 2) ^ j) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left b
  have hsum : Summable (fun j : ℕ ↦
      ∫ G : Form n D in S j, G.bwNorm ∂(law n D)) :=
    Summable.of_nonneg_of_le hnonneg hbound hgeom
  have hint : IntegrableOn (fun G : Form n D ↦ G.bwNorm) (⋃ j, S j) (law n D) :=
    integrableOn_iUnion_of_summable_integral_norm
      (fun _j ↦ (integrable_bwNorm n D).integrableOn) (by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (Form.bwNorm_nonneg _)] using hsum)
  have hpair : Pairwise (fun i j ↦ AEDisjoint (law n D) (S i) (S j)) := by
    intro i j hij
    exact (pairwise_disjoint_dyadicSmallHessianPiece n D t hij).aedisjoint
  calc
    ∫ G : Form n D in dyadicSmallHessianUnion n D t, G.bwNorm ∂(law n D) =
        ∑' j : ℕ, ∫ G : Form n D in S j, G.bwNorm ∂(law n D) := by
      rw [dyadicSmallHessianUnion]
      exact integral_iUnion_ae hnull hpair hint
    _ ≤ ∑' j : ℕ, b * ((1 : ℝ) / 2) ^ j :=
      hsum.tsum_le_tsum hbound hgeom
    _ = 8 * C * t ^ 2 := by
      rw [tsum_mul_left, tsum_geometric_two]
      dsimp [b]
      ring


theorem rawSmallHessianEvent_radius_bound {n D : ℕ} {C₀ C₄ eps : ℝ}
    (hzeroAt :
      Integrable ((rawSmallHessianEvent n D eps).indicator
        (fun _G : Form n D ↦ (1 : ℝ))) (law n D) ∧
      ∫ G : Form n D, (rawSmallHessianEvent n D eps).indicator
        (fun _H : Form n D ↦ (1 : ℝ)) G ∂(law n D) ≤ C₀ * eps ^ 2)
    (hfourAt :
      Integrable ((rawSmallHessianEvent n D eps).indicator
        (fun G : Form n D ↦ G.bwNorm ^ 4)) (law n D) ∧
      ∫ G : Form n D, (rawSmallHessianEvent n D eps).indicator
        (fun H : Form n D ↦ H.bwNorm ^ 4) G ∂(law n D) ≤ C₄ * eps ^ 2) :
    Integrable ((rawSmallHessianEvent n D eps).indicator
      (fun G : Form n D ↦ G.bwNorm)) (law n D) ∧
    ∫ G : Form n D, (rawSmallHessianEvent n D eps).indicator
      (fun H : Form n D ↦ H.bwNorm) G ∂(law n D) ≤ (C₀ + C₄) * eps ^ 2 := by
  let A := rawSmallHessianEvent n D eps
  have hA : NullMeasurableSet A (law n D) :=
    rawSmallHessianEvent_nullMeasurable
  have hRint : Integrable (A.indicator (fun G : Form n D ↦ G.bwNorm)) (law n D) :=
    (integrable_bwNorm n D).indicator₀ hA
  have hmajorInt : Integrable (fun G : Form n D ↦
      A.indicator (fun _H : Form n D ↦ (1 : ℝ)) G +
        A.indicator (fun H : Form n D ↦ H.bwNorm ^ 4) G) (law n D) :=
    hzeroAt.1.add hfourAt.1
  have hpoint (G : Form n D) :
      A.indicator (fun H : Form n D ↦ H.bwNorm) G ≤
        A.indicator (fun _H : Form n D ↦ (1 : ℝ)) G +
          A.indicator (fun H : Form n D ↦ H.bwNorm ^ 4) G := by
    by_cases hGA : G ∈ A
    · simp only [indicator_of_mem hGA]
      by_cases hR : G.bwNorm ≤ 1
      · exact hR.trans (le_add_of_nonneg_right (by positivity))
      · have hRone : 1 ≤ G.bwNorm := le_of_lt (lt_of_not_ge hR)
        exact (le_self_pow₀ hRone (by norm_num : 4 ≠ 0)).trans
          (le_add_of_nonneg_left zero_le_one)
    · simp [indicator_of_notMem hGA]
  refine ⟨hRint, ?_⟩
  calc
    ∫ G : Form n D, A.indicator (fun H : Form n D ↦ H.bwNorm) G ∂(law n D) ≤
        ∫ G : Form n D,
          (A.indicator (fun _H : Form n D ↦ (1 : ℝ)) G +
            A.indicator (fun H : Form n D ↦ H.bwNorm ^ 4) G) ∂(law n D) :=
      integral_mono hRint hmajorInt hpoint
    _ = (∫ G : Form n D, A.indicator (fun _H : Form n D ↦ (1 : ℝ)) G ∂(law n D)) +
        ∫ G : Form n D, A.indicator (fun H : Form n D ↦ H.bwNorm ^ 4) G
          ∂(law n D) := integral_add hzeroAt.1 hfourAt.1
    _ ≤ C₀ * eps ^ 2 + C₄ * eps ^ 2 := add_le_add hzeroAt.2 hfourAt.2
    _ = (C₀ + C₄) * eps ^ 2 := by ring


end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
